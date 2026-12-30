import Loss
namespace P306
noncomputable section
open scoped Classical
local notation "ρ" => (3 - 2 * Real.sqrt 2)
variable {z : ℝ}
namespace State
def Wins := ∀ b d : Bool, ρ ≤ ∑' m, gained b d m

theorem missing_le (w : Wins) (p : State) : p.missing ≤ p.holes * (1 - ρ) := by
  have aux (d : Bool) : 0 ≤ p.miss d := by unfold miss; split <;> norm_num
  unfold missing holes
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (w p.label false) 1) (aux false))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (w p.label true) 1) (aux true))

theorem recover (w : Wins) (hz : 0 ≤ z) (hz' : z ≤ 1) (k : ℕ) (p : State) :
    stake z p * (1 - p.holes * ((1-stepGF z)/ρ + (1-ρ)^k)) ≤ value z p := by
  have gap : 0 ≤ 1-stepGF z := sub_nonneg.mpr (ha.gas_le_one hz hz')
  have hp := ratio_root.1
  have hq : 0 ≤ 1-ρ := by linarith [ratio_root.2.1]
  have sp := stake_pos hz p
  induction k generalizing p with
  | zero =>
    by_cases d : doneAt p.path
    · simpa [zeros p d] using leaf hz hz' p d
    have h := one_le_mul_of_one_le_of_one_le (holes_ge p d)
      (show 1 ≤ (1-stepGF z)/ρ + (1-ρ)^0 by
        rw [pow_zero]; exact le_add_of_nonneg_left (div_nonneg gap hp.le))
    exact (mul_nonpos_of_nonneg_of_nonpos sp (sub_nonpos.mpr h)).trans
      (tsum_nonneg (inside_pos hz p))
  | succ k ih =>
    by_cases d : doneAt p.path
    · simpa [zeros p d] using leaf hz hz' p d
    have hr := add_nonneg (div_nonneg gap hp.le) (pow_nonneg hq k)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ sp) (next_le p d hz hz' _ hr (fun q ↦ ih q (stake_pos hz q)))
    have h := mul_le_mul_of_nonneg_right (missing_le w p) hr
    have hg := mul_le_mul_of_nonneg_right (holes_ge p d) gap
    have e := mul_div_cancel₀ (1-stepGF z) hp.ne'
    rw [pow_succ]
    nlinarith only [h, hg, congrArg (fun v ↦ p.holes*v) e]

theorem lower (w : Wins) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    1 - 2 / ρ * (1 - stepGF z) ≤ ∑' s, charge z s := by
  have hq : 0 ≤ 1-ρ := by linarith [ratio_root.2.1]
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one hq (sub_lt_self 1 ratio_root.1)
  have aux (k : ℕ) : 1 - 2 * ((1 - stepGF z)/ρ + (1-ρ)^k) ≤ ∑' s, charge z s := by
    have h := add_le_add (recover w hz hz' k (start false)) (recover w hz hz' k (start true))
    rw [initial hz hz'] at h
    simp only [stake, holes, miss, start, cost, hits, List.not_mem_nil, false_and,
      exists_false, if_false, pow_zero] at h
    linarith only [h]
  have lim := (tendsto_const_nhds (x:=(1-stepGF z)/ρ)).add t
  have res := le_of_tendsto ((tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=(2:ℝ))).mul lim)) (Filter.Eventually.of_forall aux)
  rw [add_zero] at res
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact res

theorem normalized (w : Wins) : ∑' s : Stop, s.mass = 1 := by
  apply le_antisymm Stop.total_le
  simpa only [gf_one,sub_self,mul_zero,sub_zero,charge,mul_one,Stop.mass] using
    lower w zero_le_one le_rfl
end State
end
end P306
