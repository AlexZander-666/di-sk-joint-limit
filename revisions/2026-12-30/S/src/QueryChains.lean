import QueryStraight
import WFull

namespace P306.Query
open Q2

abbrev chainFits (t : Option ℕ) (n : ℕ) := t = none ∨ t = some n

def chainZeros (q : request) : Bool :=
  zeroOK (q 0) && zeroOK (q 1) && zeroOK (q 6) && zeroOK (q 7)

theorem chain_iff (q : request) (i j : ℕ) :
    accepts q (chainVector i j) ↔ chainZeros q = true ∧ chainFits (q 2) i ∧ chainFits (q 3) j ∧
      chainFits (q 4) (i+j) ∧ chainFits (q 5) (i+j) := by
  simp only [chainZeros, Bool.and_eq_true, zeroOK, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨⟨⟨h 0,h 1⟩,h 6⟩,h 7⟩,h 2,h 3,h 4,h 5⟩
  · rintro ⟨⟨⟨⟨h₀,h₁⟩,h₆⟩,h₇⟩,h₂,h₃,h₄,h₅⟩ k
    fin_cases k <;> assumption

theorem geom_sum (x : Option ℕ) :
    (∑' i : ℕ, if chainFits x i then rho.val ^ i else 0) = (geom x).val := by
  cases x with
  | none => simp [chainFits, geom, tsum_geometric_of_lt_one rho_pos.le rho_lt_one]
  | some n => simp [chainFits, geom, tsum_ite_eq']

theorem free_chains_sum (x y : Option ℕ) :
    (∑' i : ℕ, ∑' j : ℕ, if chainFits x i ∧ chainFits y j then rho.val ^ (1 + (i+j)) else 0) =
      (rho * geom x * geom y).val := by
  rw [val_mul, val_mul, ← geom_sum, ← geom_sum, ← tsum_mul_left (a:=rho.val), ← tsum_mul_right]
  apply tsum_congr
  intro i
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  by_cases hx : chainFits x i <;> by_cases hy : chainFits y j <;>
    simp [hx, hy, pow_add, mul_assoc]

def chainWays (t : ℕ) (x y : Option ℕ) : ℕ :=
  match x, y with
  | none, none => t + 1
  | some a, none | none, some a => if a ≤ t then 1 else 0
  | some a, some b => if a + b = t then 1 else 0

theorem fixed_chains_sum (t : ℕ) (x y : Option ℕ) :
    (∑' i : ℕ, ∑' j : ℕ,
      if chainFits x i ∧ chainFits y j ∧ i+j = t then rho.val ^ (1 + (i+j)) else 0) =
      (chainWays t x y : ℝ) * rho.val ^ (1+t) := by
  have e (i : ℕ) : (∑' j : ℕ,
      if chainFits x i ∧ chainFits y j ∧ i+j = t then rho.val ^ (1 + (i+j)) else 0) =
      if chainFits x i ∧ chainFits y (t-i) ∧ i ≤ t then rho.val ^ (1+t) else 0 := by
    rw [tsum_eq_single (t-i)]
    · by_cases h : i ≤ t
      · simp [Nat.add_sub_of_le h, h]
      · simp [h, show i + (t-i) ≠ t by omega]
    · intro j hj
      simp [show i+j ≠ t by omega]
  simp_rw [e]
  cases x with
  | some a =>
    rw [tsum_eq_single a]
    · cases y with
      | none => by_cases h : a ≤ t <;> simp [chainFits, chainWays,h]
      | some b =>
        by_cases ha : a ≤ t
        · by_cases hb : a+b = t <;> simp [chainWays, chainFits, ha, show b = t-a ↔ a+b=t by omega, hb]
        · simp [chainWays, chainFits, ha, show a+b ≠ t by omega]
    · intro i hi
      simp [chainFits, Ne.symm hi]
  | none =>
    cases y with
    | none =>
      rw [tsum_eq_sum (s := Finset.range (t+1)) (by
        intro i hi
        rw [Finset.mem_range] at hi
        simp [show ¬ i ≤ t by omega])]
      have e' (i : ℕ) (hi : i ∈ Finset.range (t+1)) : i ≤ t :=
        Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp +contextual [chainFits, chainWays, e']
    | some b =>
      rw [tsum_eq_single (t-b)]
      · by_cases hb : b ≤ t
        · simp [chainFits, chainWays, hb, Nat.sub_sub_self hb]
        · simp [chainFits, chainWays, hb, show b ≠ t-(t-b) by omega]
      · intro i hi
        simp [chainFits]
        intro h₁ h₂; omega

theorem chainFormula_all (q : request) : chainFormula q := by
  unfold chainFormula
  simp only [chain_iff]
  by_cases hz : chainZeros q = true
  · simp only [hz, true_and]
    unfold twoChains
    rw [if_pos (show (zeroOK (q 0) && zeroOK (q 1) && zeroOK (q 6) && zeroOK (q 7)) = true from hz)]
    cases ht : (q 4).or (q 5) with
    | none =>
      have he : q 4 = none ∧ q 5 = none := by
        cases h : q 4 <;> simp [h] at ht ⊢
        exact ht
      simp only [he.1, he.2, chainFits, true_or, and_true]
      exact free_chains_sum _ _
    | some t =>
      have he (n : ℕ) : chainFits (q 4) n ∧ chainFits (q 5) n ↔
          (chainFits (q 4) t ∧ chainFits (q 5) t) ∧ n=t := by
        cases h : q 4 <;> simp [h] at ht ⊢ <;> grind
      have he' (i j : ℕ) := he (i+j)
      simp only [he']
      by_cases hh : chainFits (q 4) t ∧ chainFits (q 5) t
      · simp only [hh, true_and]
        rw [fixed_chains_sum]
        rw [if_true, val_mul, val_pow]
        change _ = val (⟨chainWays t (q 2) (q 3), 0⟩ : Q2) * _
        simp [val]
      · simp only [hh, false_and, and_false, if_false, tsum_zero]
        rw [val_zero]
  · unfold twoChains
    rw [if_neg (show ¬ (zeroOK (q 0) && zeroOK (q 1) && zeroOK (q 6) && zeroOK (q 7)) = true from hz)]
    simp [hz]

end P306.Query
