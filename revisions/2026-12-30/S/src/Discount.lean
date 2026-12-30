import State
namespace P306
open Finset
noncomputable section
open scoped Classical
local notation "ρ" => (3 - 2 * Real.sqrt 2)
def charge (z : ℝ) (s : Stop) := (ρ * z)^cost s.path / 2
variable {z : ℝ}
theorem charge_pos (hz : 0 ≤ z) (s : Stop) : 0 ≤ charge z s :=
  div_nonneg (pow_nonneg (mul_nonneg ratio_root.1.le hz) _) (by norm_num)
theorem charge_sum (hz : 0 ≤ z) (hz' : z ≤ 1) : Summable (charge z) := by
  apply Stop.summable_mass.of_nonneg_of_le (charge_pos hz)
  intro s
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ratio_root.1.le hz)
    (mul_le_of_le_one_right ratio_root.1.le hz') _) (by norm_num : (0 : ℝ) ≤ 2)

namespace State
def inside (z : ℝ) (p : State) (s : Stop) :=
  if p.acceptsStop s then charge z s else 0
def value (z : ℝ) (p : State) := ∑' s, inside z p s

theorem inside_pos (hz : 0 ≤ z) (p : State) (s : Stop) : 0 ≤ inside z p s := by
  unfold inside
  split
  · exact charge_pos hz s
  · exact le_rfl

theorem inside_sum (hz : 0 ≤ z) (hz' : z ≤ 1) (p : State) : Summable (inside z p) := by
  apply (charge_sum hz hz').of_nonneg_of_le (inside_pos hz p)
  intro s
  unfold inside
  split
  · exact le_rfl
  · exact charge_pos hz s

def stake (z : ℝ) (p : State) := (ρ*z)^cost p.path / 2
theorem leaf (hz : 0 ≤ z) (hz' : z ≤ 1) (p : State) (h : doneAt p.path) :
    stake z p ≤ value z p := by
  let s : Stop := ⟨p.path,p.label,⟨h,p.early⟩,p.valid⟩
  have ha : p.acceptsStop s := ⟨[],by simp [s],rfl⟩
  have he : inside z p s = stake z p := if_pos ha
  rw [← he]
  exact (inside_sum hz hz' p).le_tsum s (fun t _ ↦ inside_pos hz p t)

theorem part (hz : 0 ≤ z) (hz' : z ≤ 1) (p : State) (h : ¬ doneAt p.path)
    (S : Finset (Move p.label)) :
    ∑ m ∈ S, value z (p.push h m) ≤ value z p := by
  let f := fun m ↦ inside z (p.push h m)
  have sm : ∀ m ∈ S, Summable (f m) := fun _ _ ↦ inside_sum hz hz' _
  change ∑ m ∈ S, ∑' s, f m s ≤ _
  rw [← Summable.tsum_finsetSum sm]
  refine Summable.tsum_le_tsum ?_ (summable_sum sm) (inside_sum hz hz' p)
  intro s
  by_cases g : ∃ m ∈ S, (p.push h m).acceptsStop s
  · obtain ⟨m,hm,em⟩ := g
    rw [sum_eq_single_of_mem m hm]
    · simp [f, inside, em, parent p h m s em]
    · intro k _ ne
      have hk : ¬ (p.push h k).acceptsStop s := fun e ↦ ne (unique p h s k m e em)
      exact if_neg hk
  · push Not at g
    have he : ∀ m ∈ S, f m s = 0 := fun m hm ↦ if_neg (g m hm)
    rw [sum_eq_zero he]
    exact inside_pos hz p s

theorem initial (hz : 0 ≤ z) (hz' : z ≤ 1) :
    value z (start false) + value z (start true) = ∑' s, charge z s := by
  unfold value
  rw [← (inside_sum hz hz' _).tsum_add (inside_sum hz hz' _)]
  apply tsum_congr
  intro s
  simp [inside, start, acceptsStop]
  cases topLabel s.path s.label <;> simp
end State
end
end P306
