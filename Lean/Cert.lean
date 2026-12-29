import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace P306

/-- Denominator and integer square root from §9. -/
def certDen (c ε : ℚ) : ℕ := ⌊|c| / ε⌋₊ + 1

def certRoot (m : ℕ) : ℕ := Nat.sqrt (2 * m ^ 2)

theorem certDen_pos (c ε : ℚ) : 0 < certDen c ε := Nat.succ_pos _

theorem certDen_width (c ε : ℚ) (hε : 0 < ε) : |c| / (certDen c ε : ℚ) < ε := by
  have hm : (0 : ℚ) < certDen c ε := by exact_mod_cast certDen_pos c ε
  have h : |c| / ε < (certDen c ε : ℚ) := by
    simpa only [certDen, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (|c| / ε)
  rw [div_lt_iff₀ hm, mul_comm]
  exact (div_lt_iff₀ hε).mp h

theorem certRoot_spec (m : ℕ) :
    certRoot m ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 < (certRoot m + 1) ^ 2 :=
  ⟨Nat.sqrt_le' _, Nat.lt_succ_sqrt' _⟩

def rootLo (m : ℕ) : ℚ := (certRoot m : ℚ) / m
def rootHi (m : ℕ) : ℚ := ((certRoot m : ℚ) + 1) / m

theorem rootBounds (m : ℕ) (hm : 0 < m) :
    (rootLo m : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 < (rootHi m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ certRoot m := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ 2 := by norm_num
  obtain ⟨hl, hu⟩ := certRoot_spec m
  simp only [rootLo, rootHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one]
  constructor
  · rw [Real.le_sqrt (div_nonneg hk hm'.le) ht, div_pow, div_le_iff₀ (pow_pos hm' 2)]
    exact_mod_cast hl
  · rw [Real.sqrt_lt ht (div_nonneg (add_nonneg hk zero_le_one) hm'.le),
      div_pow, lt_div_iff₀ (pow_pos hm' 2)]
    exact_mod_cast hu

/-- Unclipped endpoints, sorted by the sign of c. The c = 0 branch is a singleton. -/
def rawBounds (a c ε : ℚ) : ℚ × ℚ :=
  if c = 0 then (a, a)
  else
    let m := certDen c ε
    let l := a + c * rootLo m
    let u := a + c * rootHi m
    if 0 ≤ c then (l, u) else (u, l)

theorem rawBounds_spec (a c ε : ℚ) :
    ((rawBounds a c ε).1 : ℝ) ≤ a + c * Real.sqrt 2 ∧
    (a : ℝ) + c * Real.sqrt 2 ≤ (rawBounds a c ε).2 ∧
    (rawBounds a c ε).2 - (rawBounds a c ε).1 = |c| / (certDen c ε : ℚ) := by
  obtain ⟨hl, hu⟩ := rootBounds _ (certDen_pos c ε)
  by_cases hz : c = 0
  · simp [rawBounds, hz]
  by_cases hc : 0 ≤ c
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    simp only [rawBounds, if_neg hz, if_pos hc, Rat.cast_add, Rat.cast_mul, abs_of_nonneg hc]
    refine ⟨add_le_add_right (mul_le_mul_of_nonneg_left hl hc') _,
      add_le_add_right (mul_le_mul_of_nonneg_left hu.le hc') _, ?_⟩
    unfold rootLo rootHi
    ring
  · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast (lt_of_not_ge hc).le
    simp only [rawBounds, if_neg hz, if_neg hc, Rat.cast_add, Rat.cast_mul,
      abs_of_neg (lt_of_not_ge hc)]
    refine ⟨add_le_add_right (mul_le_mul_of_nonpos_left hu.le hc') _,
      add_le_add_right (mul_le_mul_of_nonpos_left hl hc') _, ?_⟩
    unfold rootLo rootHi
    ring

def clipBounds (q : ℚ × ℚ) : ℚ × ℚ := (max 0 q.1, min 1 q.2)

def encloses (p : ℝ) (q : ℚ × ℚ) : Prop :=
  0 ≤ q.1 ∧ (q.1 : ℝ) ≤ p ∧ p ≤ (q.2 : ℝ) ∧ q.2 ≤ 1

theorem clipBounds_spec (q : ℚ × ℚ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : (q.1 : ℝ) ≤ p) (hu : p ≤ (q.2 : ℝ)) :
    encloses p (clipBounds q) ∧ (clipBounds q).2 - (clipBounds q).1 ≤ q.2 - q.1 := by
  simp only [encloses, clipBounds, Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one]
  exact ⟨⟨le_max_left .., max_le hp hl, le_min hp' hu, min_le_left ..⟩,
    sub_le_sub (min_le_right ..) (le_max_right ..)⟩

/-- Computable rational endpoints. No real-number comparison occurs in the code. -/
def atomBounds (a c ε : ℚ) : ℚ × ℚ := clipBounds (rawBounds a c ε)

theorem atomBounds_spec (a c ε : ℚ) (hε : 0 < ε)
    (hp : 0 ≤ (a : ℝ) + c * Real.sqrt 2) (hp' : (a : ℝ) + c * Real.sqrt 2 ≤ 1) :
    encloses ((a : ℝ) + c * Real.sqrt 2) (atomBounds a c ε) ∧
    (atomBounds a c ε).2 - (atomBounds a c ε).1 < ε := by
  obtain ⟨hl, hu, hw⟩ := rawBounds_spec a c ε
  obtain ⟨he, hw'⟩ := clipBounds_spec _ _ hp hp' hl hu
  exact ⟨he, lt_of_le_of_lt hw' (hw ▸ certDen_width c ε hε)⟩

theorem atomBounds_zero (a ε : ℚ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    atomBounds a 0 ε = (a, a) := by
  simp [atomBounds, clipBounds, rawBounds, max_eq_right ha, min_eq_right ha']

/-- Expand by a rational upper bound for the distance and clip once more. -/
def widenBounds (q : ℚ × ℚ) (δ : ℚ) := clipBounds (q.1 - δ, q.2 + δ)

theorem widenBounds_spec {q : ℚ × ℚ} {δ : ℚ} {p r : ℝ}
    (he : encloses p q) (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : |r - p| ≤ (δ : ℝ)) :
    encloses r (widenBounds q δ) ∧
    (widenBounds q δ).2 - (widenBounds q δ).1 ≤ q.2 - q.1 + 2 * δ := by
  obtain ⟨_, hl, hu, _⟩ := he
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  have hl' : ((q.1 - δ : ℚ) : ℝ) ≤ r := by
    rw [Rat.cast_sub]
    linarith only [hl, hd₁]
  have hu' : r ≤ ((q.2 + δ : ℚ) : ℝ) := by
    rw [Rat.cast_add, add_comm]
    exact (sub_le_iff_le_add.mp hd₂).trans (add_le_add_right hu _)
  obtain ⟨e, w⟩ := clipBounds_spec (q.1 - δ, q.2 + δ) r hr hr' hl' hu'
  exact ⟨e, w.trans (by dsimp; exact le_of_eq (by ring))⟩

end P306
