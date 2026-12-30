import Shape
import Q2

namespace P306.Query
open Q2

/-- A continuing child on the left has one allowed nonempty sibling sign.
On the right it has two. -/
def siblingTotal (d : Bool) : Q2 := if d then tau + tau else tau
def siblingMarked (d : Bool) : Q2 := if d then 1 + 1 else 1

/-- With a nonempty sibling the gate depends only on d. If that gate
fails, only an empty sibling can still pass the query unchanged. -/
def straight (q : request) (d : Bool) : Q2 :=
  rho * (if gate q d false then 1 + siblingTotal d else if gate q d true then 1 else 0)

def straightMarked (q : request) (d : Bool) : Q2 :=
  rho * (if gate q d false then siblingMarked d else 0)

/-- A right continuation always has the sign opposite its parent. -/
def signs (left right : Q2) : RowKernel Q2 :=
  ⟨left, left + right, left + right, left⟩

def K₀ (q : request) := signs (straight q false) (straight q true)
def K₁ (q : request) := signs (straightMarked q false) (straightMarked q true)

theorem rho_pos : 0 < rho.val := by
  rw [rho_val]
  have h : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3/2)]
    norm_num
  linarith

theorem tau_lower : (1 : ℝ) ≤ 2 * tau.val := by
  have h : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  norm_num [tau, val]
  linarith

theorem normalized : rho.val * (3 + 4 * tau.val) = 1 := by
  norm_num [rho, tau, val]
  have e := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith only [e]

theorem straight_bounds (q : request) (d : Bool) :
    0 ≤ (straight q d).val ∧
    (straight q d).val ≤ rho.val * (1 + (siblingTotal d).val) := by
  have h : 0 ≤ (siblingTotal d).val := by
    cases d <;> simp [siblingTotal] <;> linarith only [tau_lower]
  unfold straight
  rw [val_mul]
  refine ⟨mul_nonneg rho_pos.le ?_, mul_le_mul_of_nonneg_left ?_ rho_pos.le⟩ <;>
    split_ifs <;> simp only [val_add, val_one, val_zero] <;> linarith only [h]

theorem straight_blocked {q : request} {d : Bool} (h : ¬gate q d false) :
    (straight q d).val ≤ rho.val := by
  rw [straight, if_neg h, val_mul]
  split_ifs <;> simp [rho_pos.le]

theorem straight_sum {q : request} (hne : q ≠ free) :
    2 * (straight q false).val + (straight q true).val ≤ 1 - rho.val := by
  have h := (straight_bounds q false).2
  have h' := (straight_bounds q true).2
  simp only [siblingTotal, Bool.false_eq_true, if_false, if_true, val_add] at h h'
  have ht := mul_le_mul_of_nonneg_left tau_lower rho_pos.le
  by_cases hg : gate q false false
  · have hn : ¬gate q true false := fun hr ↦ no_both hne ⟨hg,hr⟩
    linarith only [h, straight_blocked hn, ht, normalized]
  · linarith only [straight_blocked hg, h', ht, normalized]

theorem kernel_gap {q : request} (hne : q ≠ free) : ((K₀ q).map val).Gap rho.val := by
  have hl := (straight_bounds q false).1
  have hr := (straight_bounds q true).1
  have ht := straight_sum hne
  constructor
  · exact rho_pos
  all_goals
    simp only [K₀, signs, RowKernel.map, val_add]
    linarith only [hl, hr, ht]

theorem kernel_det_norm {q : request} (hne : q ≠ free) : (K₀ q).det.norm ≠ 0 :=
  det_norm_ne (kernel_gap hne)

end P306.Query
