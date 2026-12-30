import Critical
import Mathlib.Algebra.Order.Ring.Pow

namespace P306

local notation "ρ" => (3 - 2 * Real.sqrt 2)
local notation "τ" => (1 / Real.sqrt 2)

theorem ratio_normalize : ρ * (3 + 4 * τ) = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have ht : τ = Real.sqrt 2 / 2 := by
    apply (div_eq_iff (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne').2
    nlinarith
  rw [ht]
  nlinarith

namespace CountConv

variable {a : ℕ → ℝ} {s : ℝ}

private theorem term_le_critical (ha : CountConv a) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    a n * (ρ * s)^n ≤ a n * ρ^n :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg ratio_root.1.le hs0)
      (mul_le_of_le_one_right ratio_root.1.le hs1) n) (ha.nonneg n)

theorem gas_summable (ha : CountConv a) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Summable (fun n => a n * (ρ * s)^n) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (ha.nonneg n) (pow_nonneg (mul_nonneg ratio_root.1.le hs0) n))
    (ha.term_le_critical hs0 hs1) ha.critical_summable

theorem gas_tsum_le (ha : CountConv a) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑' n, a n * (ρ * s)^n) ≤ τ :=
  ((ha.gas_summable hs0 hs1).tsum_le_tsum (ha.term_le_critical hs0 hs1)
    ha.critical_summable).trans ha.critical_tsum.le

/-- Evaluate the quadratic recurrence at any nonnegative point of convergence. -/
theorem eval_fixed (ha : CountConv a) {r : ℝ} (hr : 0 ≤ r)
    (hf : Summable (fun n => a n * r^n)) :
    let F := ∑' n, a n * r^n
    r * (1 + 3 * F + 2 * (F * F)) = F := by
  let f := fun n => a n * r^n
  have h0 : f 0 = 0 := by simp [f, ha.zero]
  let S := ∑' n, f n
  change Summable f at hf
  have ht : HasSum (fun n => f (n+1)) S := by
    simpa [h0, S] using (hasSum_nat_add_iff' 1).mpr hf.hasSum
  have hn : ∀ n, 0 ≤ f n := fun n => mul_nonneg (ha.nonneg n) (pow_nonneg hr n)
  have habs : Summable (fun n => ‖f n‖) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact hf
  have hc := hasSum_sum_range_mul_of_summable_norm habs habs
  have hd := (((hasSum_ite_eq (0 : ℕ) (1 : ℝ)).add
    (hf.hasSum.mul_left 3)).add (hc.mul_left 2)).mul_left r
  apply HasSum.unique _ ht
  exact hd.congr_fun (fun n => ha.weighted r n)

theorem gas_le_one (ha : CountConv a) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ρ * s * (3 + 4 * ∑' n, a n * (ρ * s)^n) ≤ 1 := by
  refine le_trans ?_ ratio_normalize.le
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ratio_root.1.le hs0) |>.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ratio_root.1.le hs1)
      (by have ht : 0 ≤ τ := div_nonneg zero_le_one (Real.sqrt_nonneg _); linarith))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha.gas_tsum_le hs0 hs1) (by norm_num))

theorem gas_eq (ha : CountConv a) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ρ * s * (3 + 4 * ∑' n, a n * (ρ * s)^n) =
      1 - Real.sqrt ((1-s) * (1-ρ^2*s)) := by
  let F := ∑' n, a n * (ρ * s)^n
  have he : ρ * s * (1 + 3 * F + 2 * (F * F)) = F :=
    ha.eval_fixed (mul_nonneg ratio_root.1.le hs0) (ha.gas_summable hs0 hs1)
  have hd : (1-ρ*s*(3+4*F))^2 = (1-s) * (1-ρ^2*s) := by
    linear_combination 8 * (ρ * s) * he + s * ratio_root.2.2
  have hp : 0 ≤ 1-ρ*s*(3+4*F) := sub_nonneg.mpr (ha.gas_le_one hs0 hs1)
  rw [← hd, Real.sqrt_sq hp, sub_sub_cancel]

theorem gas_bound (ha : CountConv a) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 - ρ * s * (3 + 4 * ∑' n, a n * (ρ * s)^n) ≤ Real.sqrt (1-s) := by
  rw [ha.gas_eq hs0 hs1, sub_sub_cancel]
  exact Real.sqrt_le_sqrt (mul_le_of_le_one_right (sub_nonneg.mpr hs1)
    (sub_le_self 1 (mul_nonneg (sq_nonneg _) hs0)))

end CountConv

/-- Bernoulli's inequality avoids division by the truncation parameter at m = 1. -/
theorem half_le_one_sub_pow {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / 2 ≤ 1 - (1 - 1 / (m : ℝ))^m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm1
  let t := 1 / (m : ℝ)
  have ht : 0 ≤ t := (div_pos zero_lt_one hp).le
  have hu : t ≤ 1 := (div_le_iff₀ hp).2 (by simpa using hm1)
  have he : (m : ℝ) * t = 1 := by
    dsimp [t]
    rw [one_div, mul_inv_cancel₀ hp.ne']
  have hb : 2 ≤ (1+t)^m := by
    have h := one_add_mul_le_pow (show -2 ≤ t by linarith) m
    rw [he] at h
    norm_num at h
    exact h
  have hj : 2 * (1-t)^m ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hb (pow_nonneg (sub_nonneg.mpr hu) m)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (sub_nonneg.mpr hu))
      (by nlinarith [sq_nonneg t])
  change (1 : ℝ) / 2 ≤ 1 - (1-t)^m
  linarith only [hj]

end P306

namespace P306

local notation "ρ" => (3 - 2 * Real.sqrt 2)

/-- Convert the generating-function estimate for a stopped path to a tail bound. -/
theorem CountConv.gas_tail {a : ℕ → ℝ} (ha : CountConv a) {m : ℕ} (hm : 1 ≤ m) {p : ℝ}
    (h : let s := 1 - 1 / (m : ℝ)
         p * (1 - s^m) ≤ (2 / ρ) * (1 - ρ * s * (3 + 4 * ∑' n, a n * (ρ * s)^n))) :
    p ≤ 4 / (ρ * Real.sqrt m) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm1
  let s := 1 - 1 / (m : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr ((div_le_iff₀ hp).2 (by simpa using hm1))
  have hs1 : s ≤ 1 := sub_le_self _ (div_pos zero_lt_one hp).le
  have hr := ratio_root.1
  by_cases hpos : 0 ≤ p
  · have he : (2 / ρ) * Real.sqrt (1 - s) = 2 / (ρ * Real.sqrt m) := by
      dsimp [s]
      rw [sub_sub_cancel, Real.sqrt_div zero_le_one, Real.sqrt_one, div_mul_div_comm, mul_one]
    have hb := (mul_le_mul_of_nonneg_left (half_le_one_sub_pow hm) hpos).trans
      (h.trans (mul_le_mul_of_nonneg_left (ha.gas_bound hs0 hs1)
        (div_nonneg (by norm_num) hr.le)))
    rw [he] at hb
    rw [div_eq_mul_inv 2] at hb
    rw [div_eq_mul_inv 4]
    linarith only [hb]
  · exact (le_of_not_ge hpos).trans (div_nonneg (by norm_num)
      (mul_nonneg hr.le (Real.sqrt_nonneg _)))

end P306
