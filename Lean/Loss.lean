import Discount
import Transition
namespace P306
open Finset
open scoped Classical
noncomputable section
local notation "ρ" => (3 - 2 * Real.sqrt 2)

def stepGF (z : ℝ) := ρ*z*(3 + 4 * ∑' n, a n * (ρ*z)^n)

theorem gf_one : stepGF 1 = 1 := by
  unfold stepGF
  rw [mul_one,ha.critical_tsum,ratio_normalize]

namespace State
variable {z : ℝ}

def miss (d : Bool) (p : State) : ℝ := if hits d p.path then 0 else 1

def holes (p : State) := p.miss false + p.miss true

theorem holes_ge (p : State) (h : ¬doneAt p.path) : 1 ≤ p.holes := by
  unfold doneAt at h
  unfold holes miss
  split_ifs <;> grind

theorem zeros (p : State) (h : doneAt p.path) : p.holes = 0 := by
  simp [holes, miss, h.1, h.2]

theorem stake_pos (hz : 0 ≤ z) (p : State) : 0 ≤ stake z p :=
  div_nonneg (pow_nonneg (mul_nonneg ratio_root.1.le hz) _) (by norm_num)

theorem stake_child (z : ℝ) (p : State) (h : ¬ doneAt p.path) (m : Move p.label) :
    stake z (p.push h m) = stake z p * m.weight z := by
  simp [stake, push, cost_append, cost, Move.frame, Move.weight, pow_add]
  ring

theorem hits_child (p : State) (h : ¬ doneAt p.path) (m : Move p.label) (d : Bool) :
    hits d (p.push h m).path ↔ hits d p.path ∨ m.win d := by
  simp [hits, push, Move.win, Move.frame, or_and_right, exists_or]

theorem wtotal (b : Bool) : HasSum (Move.weight (b:=b) 1) 1 :=
  by simpa only [gf_one] using (show HasSum (Move.weight (b:=b) 1) (stepGF 1) from
    Move.hasSum_weight b zero_le_one le_rfl)

def gained (b d : Bool) (m : Move b) := if m.win d then m.weight 1 else 0

theorem gain_sum (b d : Bool) : Summable (gained b d) := by
  apply (wtotal b).summable.of_nonneg_of_le
  · intro m
    unfold gained
    split
    · exact Move.weight_nonneg zero_le_one _
    · exact le_rfl
  · intro m
    unfold gained
    split
    · exact le_rfl
    · exact Move.weight_nonneg zero_le_one _

theorem side_loss (p : State) (h : ¬ doneAt p.path) (d : Bool) :
    HasSum (fun m : Move p.label ↦ m.weight 1 * (p.push h m).miss d)
      (p.miss d * (1 - ∑' m, gained p.label d m)) := by
  apply (((wtotal p.label).sub (gain_sum p.label d).hasSum).mul_left (p.miss d)).congr_fun
  intro m
  simp only [miss, hits_child, gained]
  split_ifs <;> grind

def missing (p : State) := p.miss false * (1 - ∑' m, gained p.label false m) +
  p.miss true * (1 - ∑' m, gained p.label true m)

theorem next_le (p : State) (h : ¬ doneAt p.path) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (r : ℝ) (hr : 0 ≤ r)
    (ih : ∀ q : State, stake z q * (1 - q.holes * r) ≤ value z q) :
    stake z p * (stepGF z - p.missing * r) ≤ value z p := by
  have ws : HasSum (Move.weight (b:=p.label) z) (stepGF z) :=
    Move.hasSum_weight p.label hz hz'
  have aux := (side_loss p h false).add (side_loss p h true)
  have w := (ws.sub (aux.mul_right r)).mul_left (stake z p)
  apply le_of_tendsto w
  apply Filter.Eventually.of_forall
  intro S
  refine le_trans (sum_le_sum ?_) (part hz hz' p h S)
  intro m _
  refine le_trans ?_ (ih (p.push h m))
  rw [stake_child]
  have hw : m.weight z ≤ m.weight 1 :=
    pow_le_pow_left₀ (mul_nonneg ratio_root.1.le hz)
      (mul_le_mul_of_nonneg_left hz' ratio_root.1.le) _
  have hh : 0 ≤ (p.push h m).holes := by
    unfold holes miss
    split_ifs <;> norm_num
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (stake_pos hz p)
  rw [← mul_add, ← holes]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (mul_nonneg hh hr)]
end State
end
end P306
