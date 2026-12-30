import UniqueSpine
import Projections

namespace P306.Revision.Spine
open P306.Tree Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
local notation "ρ" => (3 - 2 * Real.sqrt 2)

def decorationProduct : Plane → ℝ
  | .leaf => 1
  | .unary p => (1/3) * decorationProduct p
  | .binary p q => (1/2) * decorationProduct p * decorationProduct q

theorem product_unit (p : Plane) :
    decorationProduct p * (planeWeight p : ℝ) = 1 := by
  induction p with
  | leaf => simp [decorationProduct,planeWeight]
  | unary t h =>
    rw [decorationProduct,planeWeight]
    push_cast
    linear_combination h
  | binary t u h g =>
    rw [decorationProduct,planeWeight]
    push_cast
    linear_combination decorationProduct u * (planeWeight u : ℝ) * h + g

theorem decoration_trial (b : Bool) (p : Plane) (d : choices p) :
    let A := (roots b (size p)).filter (fun t => plane t = some p)
    let t := decorate b p d
    0 < A.card ∧ t ∈ A ∧
    (((A.filter (· = t)).card : ℝ) / A.card = decorationProduct p) := by
  intro A t
  have ht : t ∈ A := mem_filter.mpr ⟨mem_roots.mpr
    ⟨⟨(dec_valid b p d).1,dec_size b p d⟩,dec_root b p d⟩,(dec_valid b p d).2⟩
  have hsize : 0 < size p := by cases p <;> simp [size]
  have hc : (A.card : ℝ) = planeWeight p := by
    have e := uniform_plane b p
    rw [card_roots] at e
    exact (div_left_inj' (ha.toRec.pos hsize).ne').mp e
  have ha' := card_pos.mpr ⟨_,ht⟩
  refine ⟨ha',ht,?_⟩
  rw [div_eq_iff (by exact_mod_cast ha'.ne' : (A.card : ℝ) ≠ 0),hc,product_unit]
  simp [filter_eq' _ _,ht]

theorem all_sizes (b : Bool) (n : ℕ) (h : 0 < n) :
    ∃ t : Tree, t.legal ∧ t.rootIs b ∧ t.count = n := by
  have ha' : 0 < ((roots b n).card : ℝ) := (card_roots b n).symm ▸ ha.toRec.pos h
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.cast_pos.mp ha')
  obtain ⟨⟨hl,hc⟩,hr⟩ := mem_roots.mp ht
  exact ⟨t,hl,hr,hc⟩

theorem forget (k : ℕ) (b : Bool) (D : Set (Option Plane)) :
    Tendsto (fun n => (((roots b n).filter
      (fun t => plane (cap k t) ∈ D)).card : ℝ) / (roots b n).card) atTop
      (𝓝 (μ.real {w | plane (view k (some b) w) ∈ D})) :=
  fixed_depth k (some b) (plane ⁻¹' D)

theorem mixed_tail (k : ℕ) :
    μ.real {w | k < (record w).path.length} ≤ 2 * (1-ρ)^k := by
  let f := fun s : Stop => Stop.restrict (fun s => k < s.path.length) s
  let g := fun b s => Stop.restrict (fun s => topLabel s.path s.label = b ∧
    k < s.path.length) s
  have H (b : Bool) : 2 * ∑' s, g b s ≤ 2 * (1-ρ)^k := by
    refine le_trans (le_of_eq ?_) (step_tail b k)
    rw [oldEvent]
    refine Eq.trans ?_ (tsum_subtype (s:={s : Stop | topLabel s.path s.label = b})
      (f:=fun s : Stop => @ite ℝ (k < s.path.length) (Classical.propDecidable _) (2 * s.mass) 0)).symm
    rw [← tsum_mul_left]
    apply tsum_congr
    intro s
    simp only [g,Stop.restrict,Set.indicator,Set.mem_ofPred_eq]
    split_ifs <;> first | rfl | simp_all
  have he : ∑' s, f s = (∑' s, g true s) + (∑' s, g false s) := by
    have hs (b : Bool) : Summable (g b) := Stop.rsum _
    rw [← (hs true).tsum_add (hs false)]
    apply tsum_congr
    intro s
    cases e : topLabel s.path s.label <;> simp [f,g,Stop.restrict,e]
  rw [record_law (fun s => k < s.path.length)]
  change ∑' s, f s ≤ _
  rw [he]
  linarith only [H true,H false]

theorem event_limit (E : Set Result) :
    Tendsto (fun n => finiteLaw n E) atTop (𝓝 (μ.real {w | (record w).seen ∈ E})) := by
  rw [seen_law]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [qualitative.eventually (gt_mem_nhds hε),eventually_ge_atTop 1] with n h hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (event_le_tv n hn E) h

theorem local_package :
    IsProbabilityMeasure μ ∧ Measurable record ∧
    (∀ k i A, MeasurableSet (view k i ⁻¹' A)) ∧
    (∀ k l i w, k ≤ l → cap k (view l i w) = view k i w) ∧
    (∀ k A, Tendsto (fun n => capLaw n k A) atTop (𝓝 (μ.real (view k none ⁻¹' A)))) ∧
    (∀ P : Stop → Prop, μ.real {w | P (record w)} = ∑' s, Stop.restrict P s) ∧
    (∀ k w, cost (record w).path < k → ∃ t : Tree, t.legal ∧ t.rootIs (record w).label ∧
       cap k (plug (record w).path t) = view k none w) ∧
    Tendsto totalVariation atTop (𝓝 0) :=
  ⟨prob,records_meas,view_meas,project,local_law,record_law,compatibility,qualitative⟩

end
end P306.Revision.Spine
