import WKind
import QueryLaw
import Plan
namespace P306.Query
open P306.Tree
open scoped Classical
noncomputable section
local notation "ρ" => (3 - 2 * Real.sqrt 2)

def vPart (q : request) (b d t : Bool) (k : Kind) (m : Move b) :=
  let p := markedPlan b d t k
  if m.dir = d ∧ m.next = t ∧ kind (height q) m.side = k ∧
      enabled p q ∧ accepts (child p q (!d)) m.side.X then
    m.weight 1 * V t (child p q d) else 0

def vTotal (q : request) (b d t : Bool) (k : Kind) :=
  let p := markedPlan b d t k
  if enabled p q then
    ρ * ((weight Q2.val masses (height q) (child p q (!d)) k).1 * V t (child p q d))
  else 0

def orient (d t : Bool) (k : Kind) : Kind × Kind :=
  if d then (k,.mixed t) else (.mixed t,k)

def contrib (q : request) (b d : Bool) (u : Kind × Kind) (m : Move b) :=
  if d then
    match u.2 with
    | .chain _ => 0
    | .mixed t => vPart q b true t u.1 m
  else
    match u.1 with
    | .chain _ => 0
    | .mixed t => vPart q b false t u.2 m

def share (q : request) (b d : Bool) (u : Kind × Kind) :=
  if d then
    match u.2 with
    | .chain _ => 0
    | .mixed t => vTotal q b true t u.1
  else
    match u.1 with
    | .chain _ => 0
    | .mixed t => vTotal q b false t u.2

theorem add_share (q : request) (b : Bool) (u : Kind × Kind) :
    share q b false u + share q b true u = (fullTerm masses q b u).2 := by
  rcases u with ⟨l,r⟩
  cases l <;> cases r <;>
    simp only [share, vTotal, markedPlan, fullTerm, Bool.false_eq_true, if_false, if_true]
  all_goals split <;> simp [product, weight, signed_masses, Q2.rho_val] <;> ring_nf <;> simp

theorem fit_root (h : ℕ) (hh : 0 < h) (x : Tree) (b : Bool) :
    (kind h x).root ≠ some b ↔ x.accepts b := by
  rw [kind_root hh]
  cases x <;> simp [Tree.accepts]

theorem orient_allowed (h : ℕ) (hh : 0 < h) (b d t : Bool) (k : Kind)
    (u : orient d t k ∈ (branches b h).toFinset) :
    fits h k ∧ ∀ x : Tree, kind h x = k → (if d then t ≠ b else x.accepts b) := by
  cases d <;> simp only [orient, Bool.false_eq_true, if_false, if_true, mem_branches] at u ⊢
  · exact ⟨u.2.1,fun x hx ↦ (fit_root h hh x b).mp (by rw [hx]; exact u.2.2.1)⟩
  · exact ⟨u.1, fun _ _ ↦ by simpa [Kind.root] using u.2.2.1⟩

theorem sat_height (q : request) (hne : q ≠ free) : 0 < height q := by
  by_contra! he
  apply hne
  funext i
  cases hg : q i with
  | none => rfl
  | some n => have := lt_height hg; omega

theorem skip_side (q : request) (b d t : Bool) (k : Kind) (hk : ¬mixedKind k) :
    child (markedPlan b d t k) q (!d) = free := by
  cases k with
  | mixed => exact False.elim (hk trivial)
  | chain n =>
    cases d
    · exact (skip_chain q b (.mixed t) n).2
    · exact (skip_chain q b (.mixed t) n).1

theorem vpart_sum (q : request) (hne : q ≠ free) (b d t : Bool) (k : Kind)
    (u : orient d t k ∈ (branches b (height q)).toFinset) :
    HasSum (vPart q b d t k) (vTotal q b d t k) := by
  let p := markedPlan b d t k
  by_cases he : enabled p q
  · obtain ⟨hf,hr⟩ := orient_allowed _ (sat_height q hne) b d t k u
    let U := {x : Tree // x.legal ∧ kind (height q) x = k}
    let f : U → Move b := fun x ↦ ⟨d,x.val,t,x.property.1,hr _ x.property.2⟩
    have hf1 : Function.Injective f :=
      fun _ _ eq ↦ Subtype.ext (congrArg Move.side eq)
    have hz : ∀ m ∉ Set.range f, vPart q b d t k m = 0 := by
      rintro ⟨e,x,v,hx,hv⟩ hn
      unfold vPart
      dsimp only
      apply if_neg
      rintro ⟨rfl,rfl,hk,_⟩
      exact hn ⟨⟨x,hx,hk⟩,rfl⟩
    apply (hf1.hasSum_iff hz).mp
    have hm := kind_hasSum (z:=masses) (fun _ ↦ rfl) hf (skip_side q b d t k)
    let g : U → Tree := Subtype.val
    have hz' : ∀ x ∉ Set.range g, kindMass (height q) k (child p q (!d)) x = 0 := by
      intro x hn
      apply if_neg
      rintro ⟨hx,he',_⟩
      exact hn ⟨⟨x,hx,he'⟩,rfl⟩
    have hh := (Subtype.coe_injective.hasSum_iff hz').mpr hm
    change HasSum _ (if enabled p q then _ else _)
    rw [if_pos he]
    apply ((hh.mul_right (V t (child p q d))).mul_left ρ).congr_fun
    intro x
    simp only [vPart, f, Function.comp_apply, kindMass, x.property.1, x.property.2,
      true_and, Move.weight, mul_one, pow_add, pow_one, ← show p = markedPlan b d t k from rfl, he]
    split <;> ring
  · unfold p at he
    simp [vTotal,he]
    apply hasSum_zero.congr_fun
    intro m
    simp [vPart,he]

theorem contrib_sum (q : request) (hne : q ≠ free) (b d : Bool) (u : Kind × Kind)
    (hu : u ∈ (branches b (height q)).toFinset) :
    HasSum (contrib q b d u) (share q b d u) := by
  obtain ⟨l,r⟩ := u
  cases d
  · cases l with
    | chain => exact hasSum_zero
    | mixed t => exact vpart_sum q hne b false t r hu
  · cases r with
    | chain => exact hasSum_zero
    | mixed t => exact vpart_sum q hne b true t l hu

def vstep (q : request) (b : Bool) (m : Move b) : ℝ :=
  vPart q b m.dir m.next (kind (height q) m.side) m

theorem contrib_eq (q : request) (b d : Bool) (u : Kind × Kind) (m : Move b) :
    contrib q b d u m = if m.dir = d ∧ u = orient m.dir m.next (kind (height q) m.side)
      then vstep q b m else 0 := by
  by_cases hd : m.dir = d
  · subst d
    obtain ⟨d,x,t,hx,hr⟩ := m
    rcases u with ⟨l,r⟩
    cases d
    · cases l <;> simp [orient,contrib,vstep,vPart]
      split_ifs <;> grind
    · cases r <;> simp [orient,contrib,vstep,vPart]
      split_ifs <;> grind
  · rcases u with ⟨l,r⟩
    cases d
    · cases l <;> simp [contrib,vPart,hd]
    · cases r <;> simp [contrib,vPart,hd]

theorem inserted (q : request) (hne : q ≠ free) (b : Bool) (m : Move b) :
    orient m.dir m.next (kind (height q) m.side) ∈ (branches b (height q)).toFinset := by
  have hf : fits (height q) (kind (height q) m.side) := by
    unfold kind
    split
    · trivial
    · exact min_le_right _ _
  have hr := m.rule
  by_cases hd : m.dir = true
  · simp only [hd,if_true] at hr
    simp only [orient, hd, if_true, mem_branches]
    exact ⟨hf,trivial,by simpa [Kind.root] using hr,Or.inr trivial⟩
  · simp only [if_neg hd] at hr
    simp only [orient, if_neg hd, mem_branches]
    exact ⟨trivial,hf,(fit_root _ (sat_height q hne) m.side b).mpr hr,Or.inl trivial⟩

theorem vstep_sum (q : request) (hne : q ≠ free) (b : Bool) :
    HasSum (vstep q b) (fullSum masses q b).2 := by
  let S := (branches b (height q)).toFinset
  have H := hasSum_sum (s:=S) (fun u hu ↦
    (contrib_sum q hne b false u hu).add (contrib_sum q hne b true u hu))
  simp only [add_share] at H
  have eq : (fullSum masses q b).2 = ∑ u ∈ S, (fullTerm masses q b u).2 := by
    unfold fullSum
    cases b <;> simp [S, Prod.snd_sum]
  rw [eq]
  apply H.congr_fun
  intro m
  simp only [contrib_eq]
  have hh : orient m.dir m.next (kind (height q) m.side) ∈ S := inserted q hne b m
  cases d : m.dir <;> rw [d] at hh <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    true_and, false_and, if_false, add_zero, zero_add, Finset.sum_ite_eq', if_pos hh]
end
end P306.Query
