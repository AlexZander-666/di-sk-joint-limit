import Ratio
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination

namespace P306

open PowerSeries

/-- Fixed root, empty tree excluded. -/
structure CountConv (a : ℕ → ℝ) : Prop where
  zero : a 0 = 0
  step : ∀ n : ℕ, a (n+1) = (if n = 0 then 1 else 0) + 3 * a n +
    2 * ∑ i ∈ Finset.range (n+1), a i * a (n-i)

namespace CountConv

variable {a : ℕ → ℝ}

private theorem coeff_num_mul (m : ℕ) [m.AtLeastTwo] (n : ℕ) (f : ℝ⟦X⟧) :
    coeff n (ofNat(m) * f) = ofNat(m) * coeff n f := by
  simpa only [map_ofNat] using coeff_C_mul n f (ofNat(m) : ℝ)

theorem series (ha : CountConv a) :
    PowerSeries.mk a = X * (1 + 3 * PowerSeries.mk a + 2 * (PowerSeries.mk a * PowerSeries.mk a)) := by
  ext n
  cases n with
  | zero => simp [ha.zero, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_mk, coeff_succ_X_mul, map_add, map_add, coeff_one,
      coeff_num_mul, coeff_num_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simpa only [coeff_mk] using ha.step n

/-- Eliminating the quadratic term after differentiation gives a linear equation. -/
theorem differential (f : ℝ⟦X⟧) (h : f = X * (1 + 3 * f + 2 * (f * f))) :
    X * (derivative ℝ f) - 6 * (X * (X * (derivative ℝ f))) +
      X * (X * (X * (derivative ℝ f))) = -f + 3 * (X * f) + 2 * X := by
  have hd := congrArg (derivative ℝ) h
  have h2 : derivative ℝ 2 = 0 := by
    simpa using (derivative ℝ).map_natCast 2
  have h3 : derivative ℝ 3 = 0 := by
    simpa using (derivative ℝ).map_natCast 3
  simp only [Derivation.leibniz, map_add, derivative_one, derivative_X, h2, h3,
    smul_eq_mul] at hd
  let H : ℝ⟦X⟧ := 1 - 3 * X - 4 * X * f
  have e1 : X * H * derivative ℝ f = f := by
    dsimp [H]
    linear_combination X * hd - h
  have e2 : H ^ 2 = 1 - 6 * X + X ^ 2 := by
    dsimp [H]
    linear_combination -8 * X * h
  have e3 : H * f = -f + 3 * (X * f) + 2 * X := by
    dsimp [H]
    linear_combination 2 * h
  linear_combination H * e1 - X * derivative ℝ f * e2 + e3

theorem toRec (ha : CountConv a) : CountRec a := by
  have h1 : a 1 = 1 := by simpa [ha.zero] using ha.step 0
  have h2 : a 2 = 3 := by
    simpa [Finset.sum_range_succ, ha.zero, h1] using ha.step 1
  refine ⟨h1, h2, fun k => ?_⟩
  have h := congrArg (coeff (k + 1 + 1 + 1)) (differential _ ha.series)
  simp only [map_add, map_sub, map_neg, coeff_num_mul, coeff_succ_X_mul, coeff_derivative,
    coeff_mk, coeff_X, Nat.cast_add, Nat.cast_one] at h
  rw [if_neg (by omega)] at h
  norm_num [Nat.add_assoc] at h
  linarith only [h]

end CountConv

#check CountConv.series
#print axioms CountConv.series
#check CountConv.differential
#print axioms CountConv.differential
#check CountConv.toRec
#print axioms CountConv.toRec

end P306
