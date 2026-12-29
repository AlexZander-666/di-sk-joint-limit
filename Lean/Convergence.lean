import Bound
namespace P306
noncomputable section
open scoped Classical
local notation "ρ" => (3 - 2 * Real.sqrt 2)
open State

theorem wins : Wins := fun b d ↦ Move.win_lower b d
theorem stop_total : ∑' s : Stop, s.mass = 1 := normalized wins

theorem stop_deficit (n m : ℕ) (hm : m = (n+1)/2) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    Stop.excess n * (1 - z^m) ≤ 2 / ρ * (1 - stepGF z) := by
  have hr := Stop.rsum (fun s ↦ n ≤ 2 * cost s.path)
  unfold Stop.excess
  rw [← hr.tsum_mul_right]
  refine le_trans ?_ (show (∑' s : Stop, (s.mass - charge z s)) ≤ _ from ?_)
  · apply Summable.tsum_le_tsum _ (hr.mul_right _) (Stop.summable_mass.sub (charge_sum hz hz'))
    intro s
    have eq : charge z s = s.mass * z^cost s.path := by
      unfold charge Stop.mass
      rw [mul_pow]
      ring
    rw [eq, ← mul_one_sub]
    unfold Stop.restrict
    by_cases h : n ≤ 2 * cost s.path
    · rw [if_pos h]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (pow_le_pow_of_le_one hz hz' (by omega)) _) (Stop.mass_nonneg s)
    · rw [if_neg h, zero_mul]
      exact mul_nonneg (Stop.mass_nonneg s) (sub_nonneg.mpr (pow_le_one₀ hz hz'))
  · rw [Stop.summable_mass.tsum_sub (charge_sum hz hz'), stop_total]
    linarith only [lower wins hz hz']

theorem tv_rate (n : ℕ) (hn : 0 < n) (E : Set Result) :
    |finiteLaw n E - Stop.law E| ≤ 4 / (ρ * Real.sqrt (((n+1)/2 : ℕ) : ℝ)) := by
  refine (Stop.tv n hn E stop_total).trans ?_
  have hm : 1 ≤ (n+1)/2 := by omega
  apply ha.gas_tail hm
  have h : (1 : ℝ) ≤ (((n+1)/2 : ℕ) : ℝ) := by exact_mod_cast hm
  exact stop_deficit n _ rfl _ (sub_nonneg.mpr (one_div_le_one_div_of_le
    zero_lt_one h |>.trans (by norm_num))) (sub_le_self _ (by positivity))
end
end P306
