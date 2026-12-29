import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace P306

/-- Shifted two-step recursion, starting with the equation for a₃. -/
structure CountRec (a : ℕ → ℝ) : Prop where
  one : a 1 = 1
  two : a 2 = 3
  step : ∀ k : ℕ, (k + 4 : ℝ) * a (k + 3) =
    (6 * k + 15) * a (k + 2) - (k + 1 : ℝ) * a (k + 1)

theorem ratio_root :
    0 < 3 - 2 * Real.sqrt 2 ∧ 3 * (3 - 2 * Real.sqrt 2) < 1 ∧
    (3 - 2 * Real.sqrt 2)^2 = 6 * (3 - 2 * Real.sqrt 2) - 1 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (Real.sqrt 2 - 3 / 2)]
  · nlinarith
  · nlinarith

namespace CountRec

variable {a : ℕ → ℝ}

theorem bounds (ha : CountRec a) (k : ℕ) :
    0 < a (k + 1) ∧ 3 * a (k + 1) ≤ a (k + 2) ∧
      a (k + 2) * (3 - 2 * Real.sqrt 2) < a (k + 1) := by
  obtain ⟨hr, hs, he⟩ := ratio_root
  induction k with
  | zero =>
    change 0 < a 1 ∧ 3 * a 1 ≤ a 2 ∧ a 2 * (3 - 2 * Real.sqrt 2) < a 1
    rw [ha.one, ha.two]
    exact ⟨one_pos, by norm_num, hs⟩
  | succ k ih =>
    set r := 3 - 2 * Real.sqrt 2 with hroot
    obtain ⟨hx, hlo, hup⟩ := ih
    have hy : 0 < a (k + 2) := by linarith
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : 0 < (k + 1 : ℝ) := by linarith
    have hk4 : 0 < (k + 4 : ℝ) := by linarith
    have hstep := ha.step k
    refine ⟨hy, ?_, ?_⟩
    · apply le_of_mul_le_mul_left _ hk4
      have haux : 0 ≤ 3 * a (k + 2) - a (k + 1) := by linarith
      linarith only [hstep, mul_nonneg hk1.le haux]
    · apply lt_of_mul_lt_mul_left _ hk4.le
      have hd : 0 < (3 - 9 * r) * a (k + 2) :=
        mul_pos (by linarith only [hs]) hy
      have haux := mul_lt_mul_of_pos_left hup (mul_pos hk1 hr)
      linarith only [hd, haux, congrArg (· * r) hstep,
        congrArg (· * ((k + 1 : ℝ) * a (k + 2))) he]

theorem pos (ha : CountRec a) {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
  | succ k => exact (ha.bounds k).1

theorem lower (ha : CountRec a) {n d : ℕ} (hd : d < n) :
    a n * (3 - 2 * Real.sqrt 2) ^ d ≤ a (n - d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (Nat.lt_of_succ_lt hd)
    obtain ⟨k, hk⟩ : ∃ k, n - d = k + 2 := ⟨n - d - 2, by omega⟩
    rw [pow_succ, ← mul_assoc, show n - (d + 1) = k + 1 by omega]
    rw [hk] at hprev
    exact (mul_le_mul_of_nonneg_right hprev ratio_root.1.le).trans (ha.bounds k).2.2.le

end CountRec

#check CountRec.bounds
#print axioms CountRec.bounds
#check CountRec.pos
#print axioms CountRec.pos
#check CountRec.lower
#print axioms CountRec.lower

end P306
