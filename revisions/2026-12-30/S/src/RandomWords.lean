import Theorem
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

namespace P306.Revision
open P306.Tree MeasureTheory ProbabilityTheory Filter
noncomputable section
local instance wordSpace : MeasurableSpace (List Bool) := ⊤

def hit (h : ℕ) : Set (List Bool) := {w | h ≤ run w}

def safeWord {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (U : Ω → List Bool) :=
  ∀ h : ℕ, μ.real (U ⁻¹' hit h) ≤ 1 / 2^h

theorem append_event (u v : List Bool) (h : ℕ) :
    u ++ v ∈ hit h ↔ u ∈ hit (min h u.length) ∧ v ∈ hit (h-u.length) := by
  simp only [hit, Set.mem_ofPred_eq,Tail.run_append]
  have := Tail.run_le u
  split <;> omega

theorem independent_words {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U V : Ω → List Bool) (i : ℕ)
    (hi : ∀ᵐ w ∂μ, (U w).length = i) (hind : IndepFun U V μ)
    (hu : safeWord μ U) (hv : safeWord μ V) : safeWord μ (fun w => U w ++ V w) := by
  intro h
  have eq : (fun w => U w ++ V w) ⁻¹' hit h =ᵐ[μ]
      ((U ⁻¹' hit (min h i) ∩ V ⁻¹' hit (h-i)) : Set Ω) := by
    filter_upwards [hi] with w hw
    apply propext
    change U w ++ V w ∈ hit h ↔ U w ∈ hit (min h i) ∧ V w ∈ hit (h-i)
    rw [append_event,hw]
  rw [measureReal_congr eq,measureReal_def,
    hind.measure_inter_preimage_eq_mul _ _ (by trivial) (by trivial), ENNReal.toReal_mul]
  refine le_trans (mul_le_mul (hu _) (hv _) measureReal_nonneg (by positivity)) ?_
  rw [div_mul_div_comm, ← pow_add,show min h i + (h-i) = h by omega,one_mul]

/-- An arbitrary probability mixture, stated on the events used in (10).
There is no countability restriction on the mixing space. -/
theorem mixture {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    (μ : Measure Ω) (ν : Measure ι) [IsProbabilityMeasure ν] (W : Ω → List Bool)
    (P : ι → Measure (List Bool))
    (hm : ∀ h, μ.real (W ⁻¹' hit h) = ∫ i, (P i).real (hit h) ∂ν)
    (hs : ∀ᵐ i ∂ν, ∀ h, (P i).real (hit h) ≤ 1 / 2^h) :
    safeWord μ W := by
  intro h
  rw [hm]
  have ht : Integrable (fun _ : ι => (1:ℝ) / 2^h) ν := integrable_const _
  have le := integral_mono_of_nonneg
    (f:=fun i => (P i).real (hit h)) (Eventually.of_forall fun _ => measureReal_nonneg)
    ht (hs.mono fun _ he => he h)
  simpa only [integral_const,probReal_univ,one_smul] using le

end
end P306.Revision
