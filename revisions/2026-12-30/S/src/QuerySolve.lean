import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace P306

/-- Rows and columns are indexed by parent and continuing signs, in that order. -/
structure RowKernel (α : Type) where
  pp : α
  pm : α
  mp : α
  mm : α

namespace RowKernel

variable {α β : Type}

def map (f : α → β) (K : RowKernel α) : RowKernel β :=
  ⟨f K.pp, f K.pm, f K.mp, f K.mm⟩

def det [One α] [Sub α] [Mul α] (K : RowKernel α) : α :=
  (1 - K.pp) * (1 - K.mm) - K.pm * K.mp

/-- (I-K)z, in a form convenient for Cramer's rule. -/
def residual [One α] [Sub α] [Mul α] (K : RowKernel α) (z : α × α) : α × α :=
  ((1 - K.pp) * z.1 - K.pm * z.2, (1 - K.mm) * z.2 - K.mp * z.1)

def solve [One α] [Sub α] [Mul α] [Add α] [Div α]
    (K : RowKernel α) (b : α × α) : α × α :=
  (((1 - K.mm) * b.1 + K.pm * b.2) / K.det,
   ((1 - K.pp) * b.2 + K.mp * b.1) / K.det)

/-- The first-order right side includes the marked sibling. -/
def augment [Add α] [Mul α] (K₁ : RowKernel α) (b w : α × α) : α × α :=
  (b.1 + (K₁.pp * w.1 + K₁.pm * w.2), b.2 + (K₁.mp * w.1 + K₁.mm * w.2))

/-- Output is ((W+, W-), (V+, V-)). -/
def solveDual [One α] [Sub α] [Mul α] [Add α] [Div α]
    (K K₁ : RowKernel α) (b₀ b₁ : α × α) : (α × α) × (α × α) :=
  let w := K.solve b₀
  (w, K.solve (K₁.augment b₁ w))

/-- Nonnegative transition entries and a common row deficit. -/
structure Gap (K : RowKernel ℝ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  pp : 0 ≤ K.pp
  pm : 0 ≤ K.pm
  mp : 0 ≤ K.mp
  mm : 0 ≤ K.mm
  plus : K.pp + K.pm ≤ 1 - ρ
  minus : K.mp + K.mm ≤ 1 - ρ

variable {K : RowKernel ℝ} {ρ : ℝ}

theorem det_pos (h : K.Gap ρ) : 0 < K.det := by
  have h₁ : K.pm < 1 - K.pp := by linarith only [h.plus, h.pos]
  have h₂ : K.mp < 1 - K.mm := by linarith only [h.minus, h.pos]
  exact sub_pos.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂.le h.pm)
    (mul_lt_mul_of_pos_right h₁ (lt_of_le_of_lt h.mp h₂)))

theorem residual_solve (h : K.Gap ρ) (b : ℝ × ℝ) : K.residual (K.solve b) = b := by
  have hd := (det_pos h).ne'
  apply Prod.ext <;> simp only [residual, solve, ← mul_div_assoc, ← sub_div]
  · rw [div_eq_iff hd]
    unfold det
    ring
  · rw [div_eq_iff hd]
    unfold det
    ring

theorem solve_residual (h : K.Gap ρ) (z : ℝ × ℝ) : K.solve (K.residual z) = z := by
  have hd := (det_pos h).ne'
  apply Prod.ext <;> simp only [solve, residual, div_eq_iff hd] <;> unfold det <;> ring

theorem residual_iff (h : K.Gap ρ) (b z : ℝ × ℝ) :
    K.residual z = b ↔ z = K.solve b := by
  constructor
  · intro hz
    rw [← hz, solve_residual h]
  · rintro rfl
    exact residual_solve h _

theorem residual_bijective (h : K.Gap ρ) : Function.Bijective K.residual :=
  ⟨Function.LeftInverse.injective (solve_residual h),
    Function.RightInverse.surjective (residual_solve h)⟩

/-- Both coefficient equations of (I-K₀-uK₁)(W+uV)=B₀+uB₁, with u²=0. -/
def DualEq (K K₁ : RowKernel ℝ) (b₀ b₁ : ℝ × ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  K.residual z.1 = b₀ ∧ K.residual z.2 = K₁.augment b₁ z.1

theorem dual_iff (h : K.Gap ρ) (K₁ : RowKernel ℝ) (b₀ b₁ : ℝ × ℝ)
    (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    K.DualEq K₁ b₀ b₁ z ↔ z = K.solveDual K₁ b₀ b₁ := by
  rw [DualEq, residual_iff h, residual_iff h]
  constructor
  · rintro ⟨hw, hv⟩
    exact Prod.ext hw (hw ▸ hv : z.2 = K.solve (K₁.augment b₁ (K.solve b₀)))
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem dual_unique (h : K.Gap ρ) (K₁ : RowKernel ℝ) (b₀ b₁ : ℝ × ℝ) :
    ∃! z, K.DualEq K₁ b₀ b₁ z :=
  ⟨_, (dual_iff h K₁ b₀ b₁ _).mpr rfl, fun z hz ↦ (dual_iff h K₁ b₀ b₁ z).mp hz⟩

theorem fixed_iff (K : RowKernel ℝ) (b z : ℝ × ℝ) :
    z = K.augment b z ↔ K.residual z = b := by
  rw [Prod.ext_iff, Prod.ext_iff]
  simp only [augment, residual]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor
  · linarith only [h₁]
  · linarith only [h₂]
  · linarith only [h₁]
  · linarith only [h₂]

theorem dual_fixed_iff (h : K.Gap ρ) (K₁ : RowKernel ℝ) (b₀ b₁ : ℝ × ℝ)
    (w v : ℝ × ℝ) :
    w = K.augment b₀ w ∧ v = K.augment (K₁.augment b₁ w) v ↔
    (w, v) = K.solveDual K₁ b₀ b₁ := by
  rw [fixed_iff, fixed_iff]
  exact dual_iff h K₁ b₀ b₁ (w, v)

end RowKernel
end P306
