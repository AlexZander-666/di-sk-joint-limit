import WKind

namespace P306.Query
open P306.Tree Finset
open scoped Classical
noncomputable section
local notation "ρ" => (3 - 2 * Real.sqrt 2)

def nodeMass (s : Bool) (q : request) (v : Tree × Tree) : ℝ :=
  let t := node s v.1 v.2
  if matchesW s q t then ρ^t.count else 0

theorem node_hasSum (s : Bool) (q : request) : HasSum (nodeMass s q) (W s q) := by
  let f := (fun v : Tree × Tree => node s v.1 v.2)
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp_all [f]
  have hz : ∀ t ∉ Set.range f, (if matchesW s q t then ρ^t.count else 0) = 0 := by
    intro t ht
    apply if_neg
    intro hm
    cases t with
    | nil => exact hm.2.1
    | node c l r =>
      have he : c = s := hm.2.1
      subst c
      exact ht ⟨(l,r),rfl⟩
  exact (hi.hasSum_iff hz).mpr (W_hasSum s q)

def groupMass (s : Bool) (q : request) (u : Kind × Kind) (v : Tree × Tree) : ℝ :=
  if (kind (height q) v.1, kind (height q) v.2) = u then nodeMass s q v else 0

theorem group_iff (s : Bool) {q : request} (hq : q ≠ free) {u : Kind × Kind}
    (hu : u ∈ (branches s (height q)).toFinset) (l r : Tree) :
    ((kind (height q) l, kind (height q) r) = u ∧ matchesW s q (node s l r)) ↔
    let p := planOf s u.1 u.2
    enabled p q ∧ (l.legal ∧ kind (height q) l = u.1 ∧ accepts (child p q false) l.X) ∧
      (r.legal ∧ kind (height q) r = u.2 ∧ accepts (child p q true) r.X) := by
  constructor
  · rintro ⟨rfl,hl,_,_,ha⟩
    obtain ⟨hp,hle,hri⟩ := (node_transfer q s l r hq hl).mp ha
    exact ⟨hp,⟨hl.1,rfl,hle⟩,hl.2.1,rfl,hri⟩
  · rcases u with ⟨a,b⟩
    rintro ⟨hp,⟨hl,he,hx⟩,hr,hf,hy⟩
    change kind (height q) l = a at he
    change kind (height q) r = b at hf
    subst a b
    obtain ⟨hacc,hneg⟩ := (branch_iff (positive_height hq) s l r).mp hu
    have hleg : (node s l r).legal := ⟨hl,hr,hacc⟩
    exact ⟨rfl,hleg,rfl,Or.inr hneg,(node_transfer q s l r hq hleg).mpr ⟨hp,hx,hy⟩⟩

private theorem term_pair (A B : Prop) [Decidable A] [Decidable B] (r : ℝ) (i j : ℕ) :
    (if A ∧ B then r^(1+i+j) else 0) =
      r * ((if A then r^i else 0) * (if B then r^j else 0)) := by
  by_cases a : A <;> by_cases b : B <;> simp [a,b,pow_add,mul_assoc]

theorem group_hasSum {z : request → solution ℝ} (hz : actualW z) (s : Bool)
    {q : request} (hq : q ≠ free) {u : Kind × Kind} (hu : u ∈ (branches s (height q)).toFinset) :
    HasSum (groupMass s q u) (fullTerm z q s u).1 := by
  rcases u with ⟨a,b⟩
  let p := planOf s a b
  have hl : ¬mixedKind a → child p q false = free := by
    cases a with
    | mixed => simp [mixedKind]
    | chain n => exact fun _ => (skip_chain q s b n).1
  have hr : ¬mixedKind b → child p q true = free := by
    cases b with
    | mixed => simp [mixedKind]
    | chain n => exact fun _ => (skip_chain q s a n).2
  obtain ⟨ha,hb,_⟩ := (mem_branches s _ a b).mp hu
  have hL := kind_hasSum hz ha hl
  have hR := kind_hasSum hz hb hr
  have hprod := (hL.mul hR (hL.summable.mul_of_nonneg hR.summable
    (kindMass_nonneg _ _ _) (kindMass_nonneg _ _ _))).mul_left Q2.rho.val
  by_cases he : enabled p q
  · simp only [fullTerm, show enabled (planOf s a b) q from he, if_true, product]
    apply hprod.congr_fun
    rintro ⟨l,r⟩
    have hi := group_iff s hq hu l r
    simp only [show enabled (planOf s a b) q from he, true_and] at hi
    simp only [groupMass,nodeMass,kindMass,p,Q2.rho_val,← ite_and,hi]
    exact term_pair _ _ _ _ _
  · simp only [fullTerm, show ¬ enabled (planOf s a b) q from he, if_false]
    apply hasSum_zero.congr_fun
    rintro ⟨l,r⟩
    have hi := group_iff s hq hu l r
    simp only [groupMass,nodeMass,← ite_and,hi,show ¬ enabled (planOf s a b) q from he,
      false_and,if_false]

def chainPairMass (s : Bool) (q : request) (v : Tree × Tree) : ℝ :=
  if ¬neg v.1 ∧ ¬neg v.2 then nodeMass s q v else 0

theorem split_nodeMass (s : Bool) {q : request} (hq : q ≠ free) (v : Tree × Tree) :
    nodeMass s q v = chainPairMass s q v +
      ∑ u ∈ (branches s (height q)).toFinset, groupMass s q u v := by
  rcases v with ⟨l,r⟩
  simp only [chainPairMass,groupMass,Finset.sum_ite_eq,branch_iff (positive_height hq)]
  by_cases hn : neg l ∨ neg r
  · by_cases hr : r.accepts s
    · simp [hr,hn,← not_or]
    · have h : nodeMass s q (l,r) = 0 := by
        simp [nodeMass,matchesW,Tree.legal,hr]
      simp [h]
  · simp [hn,← not_or]

theorem chainPair_summable (s : Bool) (q : request) : Summable (chainPairMass s q) := by
  have h (v : Tree × Tree) : 0 ≤ nodeMass s q v := by
    simp only [nodeMass]
    split
    · exact pow_nonneg ratio_root.1.le _
    · exact le_rfl
  apply Summable.of_nonneg_of_le _ _ (node_hasSum s q).summable
  · intro v
    unfold chainPairMass
    split; exacts [h v,le_rfl]
  · intro v
    unfold chainPairMass
    split; exacts [le_rfl,h v]

theorem W_groups {z : request → solution ℝ} (hz : actualW z) (s : Bool)
    {q : request} (hq : q ≠ free) :
    W s q = (∑' v, chainPairMass s q v) +
      ∑ u ∈ (branches s (height q)).toFinset, (fullTerm z q s u).1 := by
  have hg := hasSum_sum (s := (branches s (height q)).toFinset)
    (f := groupMass s q) (a := fun u => (fullTerm z q s u).1)
    (fun u hu => group_hasSum hz s hq hu)
  exact (node_hasSum s q).unique (((chainPair_summable s q).hasSum.add hg).congr_fun
    (split_nodeMass s hq))

end
end P306.Query
