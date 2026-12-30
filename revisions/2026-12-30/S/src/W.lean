import Transition
import Route

namespace P306.Query
open P306.Tree Finset
open scoped Classical
noncomputable section
local notation "ρ" => (3 - 2 * Real.sqrt 2)
local notation "τ" => (1 / Real.sqrt 2)

/-- Finite, legal, with a specified root and at least one negative sign. -/
def matchesW (b : Bool) (q : request) (t : Tree) : Prop :=
  t.legal ∧ t.rootIs b ∧ neg t ∧ accepts q t.X

def queryTrees (b : Bool) (q : request) (n : ℕ) : Finset Tree :=
  (roots b n).filter (fun t => neg t ∧ accepts q t.X)

theorem mem_queryTrees {b : Bool} {q : request} {n : ℕ} {t : Tree} :
    t ∈ queryTrees b q n ↔ matchesW b q t ∧ t.count = n := by
  simp only [queryTrees, mem_filter, mem_roots, matchesW]
  tauto

def W (b : Bool) (q : request) : ℝ :=
  ∑' n, ((queryTrees b q n).card : ℝ) * ρ^n

theorem query_bound (b : Bool) (q : request) (n : ℕ) :
    ((queryTrees b q n).card : ℝ) * ρ^n ≤ a n * ρ^n := by
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ratio_root.1.le n)
  rw [← card_roots b n]
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem W_summable (b : Bool) (q : request) :
    Summable (fun n => ((queryTrees b q n).card : ℝ) * ρ^n) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ratio_root.1.le n))
    (query_bound b q) ha.critical_summable

theorem W_bound (b : Bool) (q : request) : 0 ≤ W b q ∧ W b q ≤ τ :=
  ⟨tsum_nonneg (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ratio_root.1.le n)),
   ((W_summable b q).tsum_le_tsum (query_bound b q) ha.critical_summable).trans_eq
     ha.critical_tsum⟩

/-- The actual tree-indexed sum, independent of the grouping used to prove convergence. -/
theorem W_hasSum (b : Bool) (q : request) :
    HasSum (fun t : Tree => if matchesW b q t then ρ^t.count else 0) (W b q) := by
  let F := fun t : Tree => if matchesW b q t then ρ^t.count else 0
  let T := fun n => ↥(queryTrees b q n)
  let f : (Σ n, T n) → Tree := fun x => x.2.1
  have hmem : ∀ x : Σ n, T n, matchesW b q (f x) ∧ (f x).count = x.1 :=
    fun x => mem_queryTrees.mp x.2.2
  have hinj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hij : i = j := (hmem ⟨i,x⟩).2.symm.trans
      ((congrArg Tree.count he).trans (hmem ⟨j,y⟩).2)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  have hz : ∀ t ∉ Set.range f, F t = 0 := by
    intro t ht
    exact if_neg (fun hm => ht ⟨⟨t.count,t,mem_queryTrees.mpr ⟨hm,rfl⟩⟩,rfl⟩)
  apply (hinj.hasSum_iff hz).mp
  have he : ∀ x : Σ n, T n, (F ∘ f) x = ρ^x.1 := by
    intro x
    simp only [Function.comp_apply,F,if_pos (hmem x).1,(hmem x).2]
  have hs (n : ℕ) : HasSum (fun t : T n => (F ∘ f) ⟨n,t⟩)
      (((queryTrees b q n).card : ℝ) * ρ^n) := by
    rw [show ((queryTrees b q n).card : ℝ) * ρ^n = ∑ t : T n, (F ∘ f) ⟨n,t⟩ by
      simp only [he, T, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]]
    exact hasSum_fintype _
  apply (W_summable b q).hasSum.sigma_of_hasSum hs
  apply (summable_sigma_of_nonneg (f:= F ∘ f) ?_).mpr
  · exact ⟨fun n => (hs n).summable, by
      simpa only [fun n => (hs n).tsum_eq] using W_summable b q⟩
  · intro x
    rw [he]
    exact pow_nonneg ratio_root.1.le _

def leftChain : ℕ → Tree
  | 0 => nil
  | n+1 => node true (leftChain n) nil

theorem leftChain_spec (n : ℕ) :
    (leftChain n).legal ∧ ¬neg (leftChain n) ∧ (leftChain n).count = n := by
  induction n with
  | zero => simp [leftChain, legal, neg, count]
  | succ n ih => simp [leftChain, legal, neg, count, ih, Tree.accepts, Nat.add_comm]

theorem chain_only {t : Tree} (ht : t.legal) (hn : ¬neg t) :
    t = leftChain t.count := by
  obtain ⟨hl,hh,hc⟩ := leftChain_spec t.count
  exact Move.positive_unique ht hl hn hh hc.symm

theorem free_negative (n : ℕ) : queryTrees false free n = roots false n := by
  ext t
  simp only [queryTrees,mem_filter,accepts_free,and_true,and_iff_left_iff_imp]
  intro h
  have h' := (mem_roots.mp h).2
  cases t <;> simp_all [rootIs, neg]

theorem positive_split (n : ℕ) :
    roots true (n+1) = insert (leftChain (n+1)) (queryTrees true free (n+1)) := by
  ext t
  simp only [mem_insert,queryTrees,mem_filter,accepts_free,and_true]
  constructor
  · intro ht
    by_cases hn : neg t
    · exact Or.inr ⟨ht,hn⟩
    · have h := (mem_roots.mp ht).1
      exact Or.inl ((chain_only h.1 hn).trans (congrArg leftChain h.2))
  · rintro (rfl|⟨h,_⟩)
    · obtain ⟨hl,_,hc⟩ := leftChain_spec (n+1)
      exact mem_roots.mpr ⟨⟨hl,hc⟩,rfl⟩
    · exact h

theorem positive_card (n : ℕ) : (queryTrees true free (n+1)).card + 1 =
    (roots true (n+1)).card := by
  rw [positive_split, card_insert_of_notMem]
  simp [queryTrees,(leftChain_spec (n+1)).2.1]

theorem W_free_false : W false free = τ := by
  unfold W
  simp_rw [free_negative, card_roots]
  exact ha.critical_tsum

theorem W_free_true : W true free = τ - ρ / (1-ρ) := by
  have H : HasSum (fun n => a (n+1) * ρ^(n+1)) τ := by
    have hs : HasSum (fun n => a n * ρ^n) τ := ha.critical_tsum ▸ ha.critical_summable.hasSum
    simpa [a_zero] using (hasSum_nat_add_iff' 1).mpr hs
  have hg := (hasSum_geometric_of_lt_one ratio_root.1.le
    (show ρ < 1 by linarith [ratio_root.2.1])).mul_left ρ
  have h : HasSum (fun n => ((queryTrees true free (n+1)).card : ℝ) * ρ^(n+1))
      (τ - ρ / (1-ρ)) := by
    rw [div_eq_mul_inv]
    apply (H.sub hg).congr_fun
    intro n
    rw [← card_roots true, ← positive_card, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hs := (hasSum_nat_add_iff' 1).mpr (W_summable true free).hasSum
  simpa [W,queryTrees] using hs.unique h

theorem W_free (b : Bool) :
    W b free = τ - (if b then ρ / (1-ρ) else 0) := by
  cases b <;> simp [W_free_true,W_free_false]

end
end P306.Query
