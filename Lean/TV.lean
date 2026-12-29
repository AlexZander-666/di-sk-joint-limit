import TailLaw

namespace P306
open Filter Topology
noncomputable section

/-- Supremum over all events on one eight-dimensional vector. -/
def totalVariation (n : ℕ) : ℝ := ⨆ E : Set Result, |finiteLaw n E - Stop.law E|

def tvRate (n : ℕ) : ℝ :=
  4 / ((3 - 2 * Real.sqrt 2) * Real.sqrt (((n + 1) / 2 : ℕ) : ℝ))

def TVBound : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Set Result, |finiteLaw n E - Stop.law E| ≤ tvRate n

theorem uniform_one (n : ℕ) (hn : 0 < n) (E : Set Result) :
    |finiteLaw n E - Stop.law E| ≤ 1 := by
  have hp : 0 ≤ finiteLaw n E := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hq : 0 ≤ Stop.law E := tsum_nonneg (Stop.rpos _)
  have hf := finiteLaw_le_one n hn E
  have hs := Stop.law_uniform_bound E 1 (fun k hk => finiteLaw_le_one k hk E)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem event_le_tv (n : ℕ) (hn : 0 < n) (E : Set Result) :
    |finiteLaw n E - Stop.law E| ≤ totalVariation n := by
  apply le_ciSup _ E
  exact ⟨1, by rintro _ ⟨A,rfl⟩; exact uniform_one n hn A⟩

theorem tv_bound (H : TVBound) (n : ℕ) (hn : 0 < n) :
    totalVariation n ≤ min 1 (tvRate n) :=
  ciSup_le (fun E => le_min (uniform_one n hn E) (H n hn E))

/-- The threshold 1152/ε² implies ε√⌈n/2⌉ ≥ 24, while 24ρ > 4. -/
theorem tv_threshold {ε : ℝ} (he : 0 < ε) {n : ℕ} (hn : ⌈1152 / ε^2⌉₊ ≤ n) :
    0 < n ∧ tvRate n < ε := by
  have he2 := pow_pos he 2
  have h : 1152 ≤ (n : ℝ) * ε^2 := (div_le_iff₀ he2).mp (Nat.ceil_le.mp hn)
  have hpos : 0 < n := Nat.lt_of_not_ge (by
    intro hn'
    have := Nat.eq_zero_of_le_zero hn'
    norm_num [this] at h)
  let m := (n+1)/2
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by unfold m; omega)
  have hn2 : (n : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast (show n ≤ 2 * m by unfold m; omega)
  have h24 : 24 ≤ ε * Real.sqrt (m : ℝ) := by
    have hs : (24:ℝ)^2 ≤ (ε * Real.sqrt (m : ℝ))^2 := by
      rw [mul_pow, Real.sq_sqrt hm.le]
      linarith only [h, mul_le_mul_of_nonneg_right hn2 he2.le]
    exact le_of_sq_le_sq hs (mul_pos he (Real.sqrt_pos.mpr hm)).le
  have hρ : 4 < (3 - 2 * Real.sqrt 2) * 24 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sq_nonneg (12 * Real.sqrt 2 - 17)]
  refine ⟨hpos, (div_lt_iff₀ (mul_pos ratio_root.1 (Real.sqrt_pos.mpr hm))).mpr ?_⟩
  exact (hρ.trans_le (mul_le_mul_of_nonneg_left h24 ratio_root.1.le)).trans_eq (by ring)

theorem tv_epsilon (H : TVBound) {ε : ℝ} (he : 0 < ε) {n : ℕ} (hn : ⌈1152 / ε^2⌉₊ ≤ n) :
    totalVariation n < ε := by
  obtain ⟨hp,hl⟩ := tv_threshold he hn
  exact ((tv_bound H n hp).trans (min_le_right _ _)).trans_lt hl

theorem tv_tendsto (H : TVBound) : Tendsto totalVariation atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  refine ⟨⌈1152 / ε^2⌉₊, fun n hn => ?_⟩
  have hp := (tv_threshold he hn).1
  have htv := (abs_nonneg _).trans (event_le_tv n hp Set.univ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htv]
  exact tv_epsilon H he hn

theorem uniform_law (H : TVBound) : TendstoUniformly finiteLaw Stop.law atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  refine eventually_atTop.2 ⟨⌈1152 / ε^2⌉₊, fun n hn E => ?_⟩
  obtain ⟨hp,hl⟩ := tv_threshold he hn
  rw [dist_comm, Real.dist_eq]
  exact (H n hp E).trans_lt hl

theorem tv_rational (H : TVBound) {ε : ℚ} (he : 0 < ε) {n : ℕ} (hn : ⌈1152 / ε^2⌉₊ ≤ n) :
    totalVariation n < (ε : ℝ) := by
  apply tv_epsilon H (by exact_mod_cast he)
  apply Nat.ceil_le.mpr
  exact_mod_cast Nat.ceil_le.mp hn

end
end P306
