import Convolution
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals

namespace P306.CountConv

open Finset

variable {a : ℕ → ℝ}
local notation "ρ" => (3 - 2 * Real.sqrt 2)
local notation "τ" => (1 / Real.sqrt 2)

theorem nonneg (ha : CountConv a) (n : ℕ) : 0 ≤ a n := by
  cases n with
  | zero => rw [ha.zero]
  | succ k => exact (ha.toRec.bounds k).1.le

/-- At the critical point the fixed point equation has a double root. -/
theorem residual (x : ℝ) :
    ρ * (1 + 3 * x + 2 * (x * x)) - x = 2 * ρ * (x - τ) ^ 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have ht : τ = Real.sqrt 2 / 2 := by
    apply (div_eq_iff (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne').2
    nlinarith
  rw [ht]
  linear_combination -(ρ / 2 + 4 * x) * hs

theorem weighted (ha : CountConv a) (r : ℝ) (n : ℕ) :
    a (n+1) * r^(n+1) = r * ((if n = 0 then 1 else 0) + 3 * (a n * r^n) +
      2 * ∑ i ∈ range (n+1), (a i * r^i) * (a (n-i) * r^(n-i))) := by
  have h : (∑ i ∈ range (n+1), (a i * r^i) * (a (n-i) * r^(n-i))) =
      (∑ i ∈ range (n+1), a i * a (n-i)) * r^n := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have he : r^i * r^(n-i) = r^n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [← he]
    ring
  rw [h, ha.step, pow_succ]
  by_cases hn : n = 0
  · subst n
    simp only [if_true, pow_zero]
    ring
  · rw [if_neg hn]
    ring

private theorem triangle (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    (∑ n ∈ range N, ∑ i ∈ range (n+1), f i * f (n-i)) ≤
      (∑ n ∈ range N, f n) * ∑ n ∈ range N, f n := by
  rw [sum_range_diag_flip N (fun i j => f i * f j), sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N i))
    (fun j _ _ => mul_nonneg (hf i) (hf j))

theorem critical_partial (ha : CountConv a) (N : ℕ) :
    (∑ n ∈ range N, a n * ρ ^ n) ≤ τ := by
  let f := fun n => a n * ρ ^ n
  have hf : ∀ n, 0 ≤ f n := fun n => mul_nonneg (ha.nonneg n) (pow_nonneg ratio_root.1.le n)
  have ht : 0 ≤ τ := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have he : ρ * (1 + 3 * τ + 2 * (τ * τ)) = τ := by
    simpa using sub_eq_zero.mp (show ρ * (1 + 3 * τ + 2 * (τ * τ)) - τ = 0 by
      rw [residual, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
  change (∑ n ∈ range N, f n) ≤ τ
  induction N with
  | zero => rw [range_zero, sum_empty]; exact ht
  | succ N ih =>
    have hw : ∀ n, f (n+1) = ρ * ((if n = 0 then 1 else 0) + 3 * f n +
        2 * ∑ i ∈ range (n+1), f i * f (n-i)) := ha.weighted ρ
    have h0 : f 0 = 0 := by simp [f, ha.zero]
    have h1 : (∑ n ∈ range N, if n = 0 then (1 : ℝ) else 0) ≤ 1 := by
      rw [sum_ite_eq']
      split <;> norm_num
    have h2 := (triangle f hf N).trans (mul_self_le_mul_self (sum_nonneg fun n _ => hf n) ih)
    rw [sum_range_succ', h0, add_zero]
    simp_rw [hw]
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left ih (by norm_num)))
        (mul_le_mul_of_nonneg_left h2 (by norm_num))) ratio_root.1.le).trans he.le

theorem critical_summable (ha : CountConv a) :
    Summable (fun n => a n * ρ ^ n) :=
  summable_of_sum_range_le
    (fun n => mul_nonneg (ha.nonneg n) (pow_nonneg ratio_root.1.le n)) ha.critical_partial

theorem critical_tsum (ha : CountConv a) :
    (∑' n, a n * ρ ^ n) = τ := by
  let f := fun n => a n * ρ ^ n
  have hf : Summable f := ha.critical_summable
  have h0 : f 0 = 0 := by simp [f, ha.zero]
  let S := ∑' n, f n
  have ht : HasSum (fun n => f (n+1)) S := by
    simpa [h0, S] using (hasSum_nat_add_iff' 1).mpr hf.hasSum
  have hn : ∀ n, 0 ≤ f n := fun n => mul_nonneg (ha.nonneg n) (pow_nonneg ratio_root.1.le n)
  have habs : Summable (fun n => ‖f n‖) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact hf
  have hc := hasSum_sum_range_mul_of_summable_norm habs habs
  have hd := (((hasSum_ite_eq (0 : ℕ) (1 : ℝ)).add
    (hf.hasSum.mul_left 3)).add (hc.mul_left 2)).mul_left ρ
  have he : ρ * (1 + 3 * S + 2 * (S * S)) = S := by
    apply HasSum.unique _ ht
    exact hd.congr_fun (fun n => ha.weighted ρ n)
  have hz := residual S
  rw [he, sub_self] at hz
  have hp : 0 < 2 * ρ := mul_pos (by norm_num) ratio_root.1
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz.symm).resolve_left hp.ne'))

end P306.CountConv
