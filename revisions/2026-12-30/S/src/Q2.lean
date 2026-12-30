import Cert
import QuerySolve
import Mathlib.NumberTheory.Real.Irrational

namespace P306

/-- Exact arithmetic in ℚ[√2]. No floating-point operations or real oracles. -/
structure Q2 where
  a : ℚ
  c : ℚ
  deriving DecidableEq, Repr

namespace Q2

instance : Zero Q2 := ⟨⟨0, 0⟩⟩
instance : One Q2 := ⟨⟨1, 0⟩⟩
instance : Add Q2 := ⟨fun x y ↦ ⟨x.a + y.a, x.c + y.c⟩⟩
instance : Sub Q2 := ⟨fun x y ↦ ⟨x.a - y.a, x.c - y.c⟩⟩
instance : Mul Q2 :=
  ⟨fun x y ↦ ⟨x.a * y.a + 2 * x.c * y.c, x.a * y.c + x.c * y.a⟩⟩

def norm (x : Q2) : ℚ := x.a * x.a - 2 * x.c * x.c
def conj (x : Q2) : Q2 := ⟨x.a, -x.c⟩
def recip (x : Q2) : Q2 := ⟨x.a / x.norm, -x.c / x.norm⟩
instance : Div Q2 := ⟨fun x y ↦ x * y.recip⟩

def pow : Q2 → ℕ → Q2
  | _, 0 => 1
  | x, n+1 => pow x n * x

noncomputable def val (x : Q2) : ℝ := x.a + x.c * Real.sqrt 2

@[simp] theorem val_zero : val 0 = 0 := by
  change ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 = 0
  simp

@[simp] theorem val_one : val 1 = 1 := by
  change ((1 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 = 1
  simp

@[simp] theorem val_add (x y : Q2) : val (x+y) = val x + val y := by
  change val ⟨x.a + y.a, x.c + y.c⟩ = _
  simp only [val, Rat.cast_add]
  ring

@[simp] theorem val_sub (x y : Q2) : val (x-y) = val x - val y := by
  change val ⟨x.a - y.a, x.c - y.c⟩ = _
  simp only [val, Rat.cast_sub]
  ring

@[simp] theorem val_mul (x y : Q2) : val (x*y) = val x * val y := by
  change val ⟨x.a * y.a + 2 * x.c * y.c, x.a * y.c + x.c * y.a⟩ = _
  push_cast [val]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hs]

@[simp] theorem val_pow (x : Q2) (n : ℕ) : val (x.pow n) = val x ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, ih, pow_succ]

theorem val_zero_iff (x : Q2) : val x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun e ↦ e ▸ val_zero⟩
  have hc : x.c = 0 := by
    by_contra hne
    have hne' : (x.c : ℝ) ≠ 0 := by exact_mod_cast hne
    apply irrational_sqrt_two.ne_rat (-x.a / x.c)
    rw [Rat.cast_div, Rat.cast_neg, eq_div_iff hne', mul_comm]
    unfold val at h
    linarith only [h]
  have ha : x.a = 0 := by simpa [val, hc] using h
  cases x
  simp only at ha hc
  rw [ha, hc]
  rfl

theorem val_injective : Function.Injective val := by
  intro x y h
  have h' := (val_zero_iff (x - y)).mp (by rw [val_sub, h, sub_self])
  have ha : x.a - y.a = 0 := congrArg Q2.a h'
  have hc : x.c - y.c = 0 := congrArg Q2.c h'
  cases x
  cases y
  simp only at ha hc
  rw [sub_eq_zero.mp ha, sub_eq_zero.mp hc]

theorem norm_val (x : Q2) : (norm x : ℝ) = val x * val x.conj := by
  push_cast [norm, val, conj]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hs]

theorem norm_ne (x : Q2) (h : val x ≠ 0) : (norm x : ℝ) ≠ 0 := by
  rw [norm_val]
  apply mul_ne_zero h
  intro hz
  have hx := (val_zero_iff _).mp hz
  have he : x = 0 := by
    have hc : x.conj.conj = x := by simp [conj]
    rw [← hc, hx]
    change Q2.mk 0 (-0) = Q2.mk 0 0
    rw [neg_zero]
  exact h (he ▸ val_zero)

theorem val_recip (x : Q2) : val x.recip = (val x)⁻¹ := by
  by_cases h : val x = 0
  · rw [(val_zero_iff x).mp h, val_zero]
    change val ⟨(0 : ℚ) / _, -(0 : ℚ) / _⟩ = (0 : ℝ)⁻¹
    simp [val]
  have hn := norm_ne x h
  have e : val x.recip = val x.conj / (norm x : ℝ) := by
    simp only [recip, val, conj, Rat.cast_div, Rat.cast_neg]
    ring
  rw [e, div_eq_iff hn, norm_val, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

@[simp] theorem val_div (x y : Q2) : val (x/y) = val x / val y := by
  change val (x * y.recip) = _
  rw [val_mul, val_recip, div_eq_mul_inv]

def rho : Q2 := ⟨3, -2⟩
def tau : Q2 := ⟨0, 1/2⟩
def chainMass : Q2 := rho / (1 - rho)

theorem rho_val : val rho = 3 - 2 * Real.sqrt 2 := by
  norm_num [rho, val]
  ring

theorem tau_val : val tau = 1 / Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [eq_div_iff hs.ne']
  norm_num [val, tau]
  rw [mul_assoc, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem chainMass_val : val chainMass = val rho / (1 - val rho) := by
  simp [chainMass]

noncomputable def pairVal (v : Q2 × Q2) : ℝ × ℝ := (val v.1, val v.2)
noncomputable def dualVal (z : (Q2 × Q2) × (Q2 × Q2)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (pairVal z.1, pairVal z.2)

theorem det_val (K : RowKernel Q2) : val K.det = (K.map val).det := by
  simp [RowKernel.det, RowKernel.map]

theorem det_norm_ne {K : RowKernel Q2} {ρ : ℝ} (h : (K.map val).Gap ρ) :
    K.det.norm ≠ 0 := by
  have h' := norm_ne K.det (by rw [det_val]; exact (RowKernel.det_pos h).ne')
  exact_mod_cast h'

theorem solve_val (K : RowKernel Q2) (b : Q2 × Q2) :
    pairVal (K.solve b) = (K.map val).solve (pairVal b) := by
  simp [pairVal, RowKernel.solve, RowKernel.map, det_val]

theorem augment_val (K : RowKernel Q2) (b w : Q2 × Q2) :
    pairVal (K.augment b w) = (K.map val).augment (pairVal b) (pairVal w) := by
  simp [pairVal, RowKernel.augment, RowKernel.map]

theorem solveDual_val (K K₁ : RowKernel Q2) (b₀ b₁ : Q2 × Q2) :
    dualVal (K.solveDual K₁ b₀ b₁) =
      (K.map val).solveDual (K₁.map val) (pairVal b₀) (pairVal b₁) := by
  simp only [dualVal, RowKernel.solveDual, solve_val, augment_val]

def average (v : Q2 × Q2) : Q2 := (v.1 + v.2) * (⟨1/2, 0⟩ : Q2)

theorem average_val (v : Q2 × Q2) : val (average v) = (val v.1 + val v.2) / 2 := by
  rw [average, val_mul, val_add]
  have e : val ⟨1/2, 0⟩ = 1/2 := by norm_num [val]
  rw [e]
  ring

def rowProb (K K₁ : RowKernel Q2) (b₀ b₁ : Q2 × Q2) : Q2 :=
  average (K.solveDual K₁ b₀ b₁).2

def bounds (x : Q2) (ε : ℚ) := atomBounds x.a x.c ε

theorem bounds_spec (x : Q2) {p : ℝ} {ε : ℚ} (hε : 0 < ε)
    (he : p = val x) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    encloses p (bounds x ε) ∧ (bounds x ε).2 - (bounds x ε).1 < ε := by
  subst p
  exact atomBounds_spec _ _ _ hε hp hp'

variable {K K₁ : RowKernel Q2} {b₀ b₁ : Q2 × Q2} {ρ : ℝ}

/-- Apply at each query once the concrete summands give the row bound and
    the actual finite and continuation masses obey the two recurrences. -/
theorem rowProb_val (h : (K.map val).Gap ρ) (w v : ℝ × ℝ)
    (hw : w = (K.map val).augment (pairVal b₀) w)
    (hv : v = (K.map val).augment ((K₁.map val).augment (pairVal b₁) w) v) :
    (v.1 + v.2) / 2 = val (rowProb K K₁ b₀ b₁) := by
  have e := (RowKernel.dual_fixed_iff h _ _ _ w v).mp ⟨hw, hv⟩
  rw [← solveDual_val] at e
  have ev : v = pairVal (K.solveDual K₁ b₀ b₁).2 := congrArg Prod.snd e
  rw [rowProb, average_val, ev]
  rfl

theorem rowProb_bounds (h : (K.map val).Gap ρ) (w v : ℝ × ℝ)
    (hw : w = (K.map val).augment (pairVal b₀) w)
    (hv : v = (K.map val).augment ((K₁.map val).augment (pairVal b₁) w) v)
    (hp : 0 ≤ (v.1 + v.2) / 2) (hp' : (v.1 + v.2) / 2 ≤ 1)
    (ε : ℚ) (hε : 0 < ε) :
    let q := bounds (rowProb K K₁ b₀ b₁) ε
    encloses ((v.1 + v.2) / 2) q ∧ q.2 - q.1 < ε :=
  bounds_spec _ hε (rowProb_val h w v hw hv) hp hp'

end Q2
end P306
