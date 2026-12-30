import Calculations
import LawBridge

namespace P306.Revision.Citation
open P306.Tree P306.Query P306.Revision.Spine MeasureTheory Filter Topology
open scoped Classical

/-- The coefficient before multiplying by the positive root weight, in the actual law. -/
theorem linear :
    (times (Z A₀ false) (Z B₀ false)).2 = (17 * Real.sqrt 2 - 20) / 16 := by
  rw [exact_children.1, exact_children.2]
  simp only [times, product]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith only [hs]

/-- A single depth works for the whole law. We count even a cap without a
short stopped certificate as undecided, whether or not other tests decide it. -/
theorem common_depth {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, (Set.range (cap k)).Finite ∧
      μ.real {w | view k none w ∉ visible k Set.univ} < δ ∧
      ∀ᶠ n : ℕ in atTop,
        (∀ A ∈ 𝒫 (Set.range (cap k)),
          |capLaw n k A - μ.real (view k none ⁻¹' A)| < δ) ∧
        ∀ E : Set Result, |finiteLaw n E - Stop.law E| < 2 * δ := by
  obtain ⟨k,hk⟩ := (eventually_determined hδ).exists
  have included (E : Set Result) :
      {w | cost (record w).path < k ∧ (record w).seen ∈ E} ⊆
        view k none ⁻¹' visible k E := by
    intro w hw
    obtain ⟨t,ht,hr,he⟩ := compatibility k w hw.1
    exact ⟨record w,t,hw.1,hw.2,ht,hr,he⟩
  refine ⟨k,finite_caps k,?_,?_⟩
  · have sub : {w | cost (record w).path < k} ⊆ view k none ⁻¹' visible k Set.univ :=
      fun w hw => included Set.univ (show w ∈ _ from ⟨hw,Set.mem_univ _⟩)
    have hm := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono sub)
    change μ.real {w | cost (record w).path < k} ≤ μ.real (view k none ⁻¹' visible k Set.univ) at hm
    rw [record_law (fun s => cost s.path < k)] at hm
    change μ.real (view k none ⁻¹' visible k Set.univ)ᶜ < δ
    rw [measureReal_compl (view_meas _ _ _),probReal_univ]
    linarith only [hk,hm]
  · have hc : ∀ᶠ n : ℕ in atTop, ∀ A ∈ 𝒫 (Set.range (cap k)),
        |capLaw n k A - μ.real (view k none ⁻¹' A)| < δ := by
      rw [(finite_caps k).powerset.eventually_all]
      intro A _
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (local_law k A) δ hδ)
    filter_upwards [hc,eventually_ge_atTop 1] with n hn hn'
    refine ⟨hn,fun E => ?_⟩
    have lower (D : Set Result) : Stop.law D < finiteLaw n D + 2 * δ := by
      have hm : μ.real {w | cost (record w).path < k ∧ (record w).seen ∈ D} ≤
          μ.real (view k none ⁻¹' visible k D) :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (included D))
      rw [record_law (fun s => cost s.path < k ∧ s.seen ∈ D)] at hm
      have ha := (abs_lt.mp (hn (visible k D) (visible_subset k D))).1
      linarith only [hm,hk,ha,visible_le n k D,truncation_loss k D]
    have he := Stop.law_compl E
    rw [stop_total] at he
    rw [abs_lt]
    constructor <;> linarith only [he,finite_compl hn' E,lower E,lower Eᶜ]

end P306.Revision.Citation
