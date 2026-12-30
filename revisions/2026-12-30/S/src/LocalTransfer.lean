import Neighborhood
import RandomWords

namespace P306.Revision
open P306.Tree Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

def capLaw (n k : ℕ) (A : Set Tree) : ℝ :=
  (((trees n).filter (fun t => cap k t ∈ A)).card : ℝ) / (trees n).card

def visible (k : ℕ) (E : Set Result) : Set Tree :=
  {v | ∃ (s : Stop) (t : Tree), cost s.path < k ∧ s.seen ∈ E ∧
        t.legal ∧ t.rootIs s.label ∧ cap k (plug s.path t) = v}

theorem visible_subset (k : ℕ) (E : Set Result) : visible k E ⊆ Set.range (cap k) := by
  rintro v ⟨s,t,_,_,_,_,he⟩
  exact ⟨_,he⟩

theorem visible_le (n k : ℕ) (E : Set Result) :
    capLaw n k (visible k E) ≤ finiteLaw n E := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  simp only [mem_filter] at hu ⊢
  obtain ⟨hu,s,t,hk,hE,ht,hr,he⟩ := hu
  exact ⟨hu, by rw [determined _ _ _ k hk ht hr (mem_trees.mp hu).1 he]; exact hE⟩

theorem truncation_loss (k : ℕ) (E : Set Result) :
    Stop.law E + (∑' s, Stop.restrict (fun s => cost s.path < k) s) ≤
      (∑' s, Stop.restrict (fun s => cost s.path < k ∧ s.seen ∈ E) s) + 1 := by
  unfold Stop.law
  rw [← stop_total,← (Stop.rsum _).tsum_add (Stop.rsum _),
      ← (Stop.rsum _).tsum_add Stop.summable_mass]
  apply Summable.tsum_le_tsum _ ((Stop.rsum _).add (Stop.rsum _))
    ((Stop.rsum _).add Stop.summable_mass)
  intro s
  have := Stop.mass_nonneg s
  simp only [Stop.restrict]
  split_ifs <;> first | linarith | grind

/-- Conditional interface for the local-limit argument. It does not invoke the
quantitative TV theorem. Inputs: convergence for fixed neighbourhoods, the
stopped record's distribution and its compatibility with those neighbourhoods.
This is not a formalization of the external random-tree convergence theorem. -/
theorem local_transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : ℕ → Ω → Tree) (p : Ω → Stop)
    (hlocal : ∀ k A, Tendsto (fun n => capLaw n k A) atTop (𝓝 (μ.real (U k ⁻¹' A))))
    (hlaw : ∀ P : Stop → Prop, μ.real {w | P (p w)} = ∑' s, Stop.restrict P s)
    (hcap : ∀ k, ∀ᵐ w ∂μ, cost (p w).path < k →
      ∃ t : Tree, t.legal ∧ t.rootIs (p w).label ∧ cap k (plug (p w).path t) = U k w) :
    Tendsto totalVariation atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by linarith
  obtain ⟨k,hk⟩ := (eventually_determined hp).exists
  have hc : ∀ᶠ n : ℕ in atTop, ∀ A ∈ 𝒫 (Set.range (cap k)),
      μ.real (U k ⁻¹' A) - ε/3 < capLaw n k A := by
    rw [(finite_caps k).powerset.eventually_all]
    intro A _
    exact (hlocal k A).eventually (lt_mem_nhds (sub_lt_self _ hp))
  filter_upwards [hc,eventually_ge_atTop 1] with n hn hn'
  have lower (E : Set Result) : Stop.law E ≤ finiteLaw n E + 2*ε/3 := by
    let P := fun s : Stop => cost s.path < k ∧ s.seen ∈ E
    have hsub : {w | P (p w)} ≤ᵐ[μ] (U k ⁻¹' visible k E : Set Ω) := by
      filter_upwards [hcap k] with w hw
      intro hh
      obtain ⟨t,ht,hr,he⟩ := hw hh.1
      exact ⟨p w,t,hh.1,hh.2,ht,hr,he⟩
    have hle : μ.real {w | P (p w)} ≤ μ.real (U k ⁻¹' visible k E) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    rw [hlaw] at hle
    have ha := hn (visible k E) (visible_subset k E)
    unfold P at hle
    linarith only [hle,hk,ha,visible_le n k E,truncation_loss k E]
  have htv := (abs_nonneg _).trans (event_le_tv n hn' Set.univ)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg htv]
  refine lt_of_le_of_lt (b:=2*ε/3) (ciSup_le ?_) (by linarith)
  intro E
  have he := Stop.law_compl E
  rw [stop_total] at he
  rw [abs_le]
  constructor <;> linarith only [he,finite_compl hn' E,lower E,lower Eᶜ]

end
end P306.Revision
