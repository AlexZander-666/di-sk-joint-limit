import VerifiedTV
namespace P306
open scoped Classical

theorem normalized_law : Stop.law Set.univ = 1 := by
  simpa [Stop.law, Stop.restrict] using stop_total

theorem nonnegative_law (E : Set Result) : 0 ≤ Stop.law E := tsum_nonneg (Stop.rpos _)

theorem atom_total : HasSum (fun x : Result ↦ Stop.law {x}) 1 := by
  have h : HasSum Stop.mass 1 := Stop.summable_mass.hasSum_iff.mpr stop_total
  apply (h.tsum_fiberwise Stop.seen).congr_fun
  intro x
  rw [tsum_subtype]
  apply tsum_congr
  intro s
  simp [Set.indicator, Stop.restrict]

theorem event_sum (E : Set Result) :
    HasSum (fun x : Result ↦ if x ∈ E then Stop.law {x} else 0) (Stop.law E) := by
  apply ((Stop.rsum (fun s ↦ s.seen ∈ E)).hasSum.tsum_fiberwise Stop.seen).congr_fun
  intro x
  rw [tsum_subtype]
  by_cases h : x ∈ E
  · rw [if_pos h]
    apply tsum_congr
    intro s
    by_cases he : s.seen = x <;> simp [Set.indicator, Stop.restrict, he, h]
  · rw [if_neg h]
    rw [← tsum_zero (β := Stop) (α := ℝ)]
    apply tsum_congr
    intro s
    by_cases he : s.seen = x <;> simp [Set.indicator, Stop.restrict, he, h]
end P306
