import QueryEval

namespace P306.Query
open Q2

/-- Real finite and continuation weights must satisfy these identities.
Neither component is assumed equal to the output of the algorithm. -/
structure Recursions (z : request → solution ℝ) : Prop where
  initial : z free = dualVal base
  finite : ∀ q, q ≠ free →
    (z q).1 = ((K₀ q).map val).augment (rhs val z q).1 (z q).1
  marked : ∀ q, q ≠ free →
    (z q).2 = ((K₀ q).map val).augment
      (((K₁ q).map val).augment (rhs val z q).2 (z q).1) (z q).2

variable {g : request → solution Q2} {z : request → solution ℝ} {q : request}

theorem weight_val {r : request} (hr : dualVal (g r) = z r) (h : ℕ) (u : Kind) :
    pairVal (weight id g h r u) = weight val z h r u := by
  cases u with
  | chain => simp [pairVal, weight]
  | mixed b => simp only [weight, ← hr]; cases b <;> rfl

theorem product_val (r : Q2) (x y : Q2 × Q2) :
    pairVal (product r x y) = product (val r) (pairVal x) (pairVal y) := by
  simp [pairVal, product]

theorem lowerTerm_val (h : ∀ r, rank r < rank q → dualVal (g r) = z r)
    (s : Bool) (u : Kind × Kind) :
    pairVal (lowerTerm id g q s u) = lowerTerm val z q s u := by
  unfold lowerTerm
  dsimp only [id_eq]
  split
  · rename_i hu
    rw [product_val, weight_val (h _ (child_lt hu.2.1)), weight_val (h _ (child_lt hu.2.2))]
  · simp [pairVal]

theorem addMass_val (x y : Q2 × Q2) :
    pairVal (addMass x y) = addMass (pairVal x) (pairVal y) := by
  simp [pairVal, addMass]

theorem lowerSum_val (h : ∀ r, rank r < rank q → dualVal (g r) = z r)
    (s : Bool) (us : List (Kind × Kind)) :
    pairVal (lowerSum id g q s us) = lowerSum val z q s us := by
  induction us with
  | nil => cases s <;> simp [lowerSum, pairVal]
  | cons u us ih =>
    change pairVal (addMass (lowerTerm id g q s u) (lowerSum id g q s us)) =
      addMass (lowerTerm val z q s u) (lowerSum val z q s us)
    rw [addMass_val, lowerTerm_val h, ih]

theorem rhs_val (h : ∀ r, rank r < rank q → dualVal (g r) = z r) :
    dualVal (rhs id g q) = rhs val z q := by
  have hp := lowerSum_val h true (branches true (height q))
  have hm := lowerSum_val h false (branches false (height q))
  unfold rhs
  rw [← hp, ← hm]
  rfl

theorem solveAt_val (hz : Recursions z) (hne : q ≠ free)
    (h : ∀ r, rank r < rank q → dualVal (g r) = z r) :
    dualVal (solveAt q (rhs id g q)) = z q := by
  have e := rhs_val h
  have h₀ : pairVal (rhs id g q).1 = (rhs val z q).1 := congrArg Prod.fst e
  have h₁ : pairVal (rhs id g q).2 = (rhs val z q).2 := congrArg Prod.snd e
  rw [solveAt, solveDual_val, h₀, h₁]
  exact ((RowKernel.dual_fixed_iff (kernel_gap hne) _ _ _ _ _).mp
    ⟨hz.finite q hne, hz.marked q hne⟩).symm

theorem evalFuel_val (hz : Recursions z) (n : ℕ) (q : request) (h : rank q ≤ n) :
    dualVal (evalFuel n q) = z q := by
  induction n generalizing q with
  | zero =>
    have he := (rank_zero q).mp (Nat.eq_zero_of_le_zero h)
    rw [evalFuel, he, hz.initial]
  | succ n ih =>
    rw [evalFuel]
    split
    · rename_i he
      rw [he, hz.initial]
    · rename_i hne
      exact solveAt_val hz hne (fun r hr ↦ ih r (by omega))

theorem evaluate_val (hz : Recursions z) (q : request) : dualVal (evaluate q) = z q :=
  evalFuel_val hz _ _ le_rfl

theorem unique {z' : request → solution ℝ} (hz : Recursions z) (hz' : Recursions z') :
    z = z' := funext fun q ↦ (evaluate_val hz q).symm.trans (evaluate_val hz' q)

noncomputable def eventMass (z : request → solution ℝ) (q : request) :=
  ((z q).2.1 + (z q).2.2) / 2

theorem probability_val (hz : Recursions z) (q : request) :
    val (probability q) = eventMass z q := by
  rw [probability, average_val, eventMass, ← evaluate_val hz q]
  rfl

theorem interval_spec (hz : Recursions z) (q : request)
    (hp : 0 ≤ eventMass z q) (hp' : eventMass z q ≤ 1) (ε : ℚ) (hε : 0 < ε) :
    encloses (eventMass z q) (interval q ε) ∧ (interval q ε).2 - (interval q ε).1 < ε :=
  bounds_spec _ hε (probability_val hz q).symm hp hp'

end P306.Query
