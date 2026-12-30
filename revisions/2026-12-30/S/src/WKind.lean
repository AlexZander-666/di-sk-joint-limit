import WBase
import Plan
import QueryFull

namespace P306.Query
open P306.Tree Finset
open scoped Classical
noncomputable section
local notation "ρ" => (3 - 2 * Real.sqrt 2)

def fits (h : ℕ) : Kind → Prop
  | .chain n => n ≤ h
  | .mixed _ => True

def mixedKind : Kind → Prop
  | .chain _ => False
  | .mixed _ => True

def kindMass (h : ℕ) (k : Kind) (q : request) (t : Tree) : ℝ :=
  if t.legal ∧ kind h t = k ∧ accepts q t.X then ρ^t.count else 0

theorem kindMass_nonneg (h : ℕ) (k : Kind) (q : request) : 0 ≤ kindMass h k q := by
  intro t
  change 0 ≤ kindMass h k q t
  unfold kindMass
  split
  · exact pow_nonneg ratio_root.1.le _
  · exact le_rfl

theorem mixed_hasSum (h : ℕ) (b : Bool) (q : request) :
    HasSum (kindMass h (.mixed b) q) (W b q) := by
  apply (W_hasSum b q).congr_fun
  intro t
  unfold matchesW kindMass
  simp only [kind_mixed]
  congr 1
  apply propext
  cases t with
  | nil => simp [neg,rootIs]
  | node => simp only [sign,rootIs]; tauto

theorem kind_chain_iff (h n : ℕ) (t : Tree) :
    t.legal ∧ kind h t = .chain n ↔ ∃ m, min m h = n ∧ leftChain m = t := by
  constructor
  · rintro ⟨ht,hk⟩
    unfold kind at hk
    split at hk
    · contradiction
    · rename_i hn
      exact ⟨t.count,Kind.chain.inj hk,(chain_only ht hn).symm⟩
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨hl,hn,hc⟩ := leftChain_spec m
    exact ⟨hl,by simp [kind,hn,hc,hm]⟩

theorem leftChain_injective : Function.Injective leftChain := by
  intro i j h
  exact (leftChain_spec i).2.2.symm.trans ((congrArg count h).trans (leftChain_spec j).2.2)

theorem chain_hasSum {h n : ℕ} (hn : n ≤ h) :
    HasSum (kindMass h (.chain n) free) (Q2.val (chainWeight h n)) := by
  by_cases he : n = h
  · subst n
    let f := fun k => leftChain (h+k)
    have hi : Function.Injective f := fun _ _ H => Nat.add_left_cancel (leftChain_injective H)
    have hz : ∀ t ∉ Set.range f, kindMass h (.chain h) free t = 0 := by
      intro t ht
      unfold kindMass
      apply if_neg
      rintro ⟨hl,hk,_⟩
      obtain ⟨m,hm,rfl⟩ := (kind_chain_iff _ _ _).mp ⟨hl,hk⟩
      exact ht ⟨m-h,congrArg leftChain (by omega)⟩
    apply (hi.hasSum_iff hz).mp
    apply (saturated_chain h).congr_fun
    intro k
    obtain ⟨hl,hg,hc⟩ := leftChain_spec (h+k)
    simp [f, kindMass, hl, kind, hg, hc, accepts_free]
  · have hi : ∀ t, kindMass h (.chain n) free t = if t = leftChain n then ρ^n else 0 := by
      intro t
      by_cases ht : t = leftChain n
      · subst t
        obtain ⟨hl,hg,hc⟩ := leftChain_spec n
        simp [kindMass,hl,kind,hg,hc,min_eq_left hn,accepts_free]
      · rw [if_neg ht, kindMass, if_neg]
        rintro ⟨hl,hk,_⟩
        obtain ⟨m,hm,rfl⟩ := (kind_chain_iff _ _ _).mp ⟨hl,hk⟩
        exact ht (congrArg leftChain (by omega))
    rw [funext hi]
    simpa [chainWeight,he,Q2.rho_val] using hasSum_ite_eq (leftChain n) (ρ^n)

def actualW (z : request → solution ℝ) : Prop :=
  ∀ q, (z q).1 = (W true q, W false q)

theorem kind_hasSum {z : request → solution ℝ} (hz : actualW z) {h : ℕ}
    {k : Kind} (hk : fits h k) {q : request} (hf : ¬mixedKind k → q = free) :
    HasSum (kindMass h k q) (weight Q2.val z h q k).1 := by
  cases k with
  | chain n =>
    rw [hf (by simp [mixedKind])]
    exact chain_hasSum hk
  | mixed b =>
    have he : (weight Q2.val z h q (.mixed b)).1 = W b q := by
      cases b <;> simp [weight,signed,hz q]
    rw [he]
    exact mixed_hasSum h b q

theorem pass_shift (p : Projection) (d : Bool) (v : Option ℕ) (n : ℕ)
    (hp : p.pass d v = none) : (p.shift n).pass d v = none := by
  cases p <;> cases v <;> simp_all [Projection.shift, Projection.pass]

theorem pass_other (k : Kind) (p : Projection) (d e : Bool) (v : Option ℕ)
    (he : d ≠ e) (hp : p.pass d v = none) : (k.prepend e p).pass d v = none := by
  cases k with
  | chain n => exact pass_shift p d v n hp
  | mixed => cases v <;> simp [Kind.prepend, Projection.pass, he]

theorem pass_root (p : Projection) (d s : Bool) (v : Option ℕ)
    (hp : p.pass d v = none) : (rootStep s p).pass d v = none := by
  cases s
  · cases v <;> rfl
  · exact pass_shift p d v _ hp

theorem pass_base (d : Bool) (n : ℕ) (v : Option ℕ) :
    (Projection.base n).pass d v = none := by cases v <;> rfl

theorem skip_chain (q : request) (s : Bool) (k : Kind) (n : ℕ) :
    child (planOf s (.chain n) k) q false = free ∧
    child (planOf s k (.chain n)) q true = free := by
  constructor <;> funext i <;> fin_cases i <;>
    simp only [child,free,planOf,Kind.prepend.eq_1] <;>
    (try split_ifs) <;>
    repeat' first | apply pass_shift | apply pass_other _ _ _ _ _ (by decide) | apply pass_root | apply pass_base

theorem mem_branches (s : Bool) (h : ℕ) (l r : Kind) :
    (l,r) ∈ (branches s h).toFinset ↔
      fits h l ∧ fits h r ∧ r.root ≠ some s ∧ (mixedKind l ∨ mixedKind r) := by
  cases s <;> cases l <;> cases r <;>
    simp [branches,chains,Kind.root,fits,mixedKind] <;>
    repeat' first | cases ‹Bool› | split
  all_goals simp_all

theorem kind_fits (h : ℕ) (t : Tree) : fits h (kind h t) := by
  unfold kind
  split <;> simp [fits]

theorem mixed_iff (h : ℕ) (t : Tree) : mixedKind (kind h t) ↔ neg t := by
  unfold kind
  split <;> simp_all [mixedKind]

theorem kind_accepts {h : ℕ} (hh : 0 < h) (s : Bool) (t : Tree) :
    (kind h t).root ≠ some s ↔ t.accepts s := by
  rw [kind_root hh]
  cases t <;> simp [Tree.accepts]

theorem branch_iff {h : ℕ} (hh : 0 < h) (s : Bool) (l r : Tree) :
    (kind h l, kind h r) ∈ (branches s h).toFinset ↔
      r.accepts s ∧ (neg l ∨ neg r) := by
  simp only [mem_branches,kind_fits,kind_accepts hh,mixed_iff,true_and]

theorem positive_height {q : request} (hne : q ≠ free) : 0 < height q := by
  by_contra! he
  apply hne
  funext i
  cases hg : q i with
  | none => rfl
  | some n => have := lt_height hg; omega

end
end P306.Query
