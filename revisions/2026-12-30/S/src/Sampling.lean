import SpineLimit
import Controls
namespace P306.Revision.Spine
open P306.Tree MeasureTheory Filter Topology
open scoped Classical
noncomputable section
local notation "ρ" => (3 - 2 * Real.sqrt 2)
local notation "τ" => (1 / Real.sqrt 2)

/-- Size, then an actual signed tree. The size index is determined, not resampled. -/
abbrev Side (b : Bool) := Σ n, ↥(roots b n)
def sideWeight {b : Bool} (u : Side b) := ρ ^ u.1 / τ
theorem side_sums (b : Bool) : HasSum (sideWeight (b:=b)) 1 := by
  have hp : 0 < τ := by positivity
  have hs (n : ℕ) : HasSum (fun t : ↥(roots b n) => sideWeight (b:=b) ⟨n,t⟩)
      (a n * ρ^n / τ) := by
    rw [← card_roots b n, mul_div_assoc]
    simpa [sideWeight] using (hasSum_fintype (fun _ : ↥(roots b n) => ρ^n / τ))
  have ht : HasSum (fun n => a n * ρ^n / τ) 1 := by
    simpa only [div_self hp.ne'] using
      (ha.critical_summable.hasSum_iff.mpr ha.critical_tsum).div_const τ
  apply ht.sigma_of_hasSum hs
  apply (summable_sigma_of_nonneg (f:=sideWeight (b:=b)) ?_).mpr
  · exact ⟨fun n => (hs n).summable, by
      simpa only [fun n => (hs n).tsum_eq] using ht.summable⟩
  · intro u
    exact div_nonneg (pow_nonneg ratio_root.1.le _) hp.le

theorem finite_GW (b : Bool) (u : Side b) :
    ∃ p, ∃ d : choices p, decorate b p d = u.2.val ∧
      size p = u.1 ∧ ordinary p = sideWeight u := by
  obtain ⟨⟨hl,hc⟩,hr⟩ := mem_roots.mp u.2.property
  obtain ⟨p,d,e⟩ := represent b u.2.val hl hr
  have h := (dec_size b p d).symm.trans ((congrArg Tree.count e).trans hc)
  exact ⟨p,d,e,h,by rw [ordinary_mass,h]; rfl⟩

theorem uniform_plane (b : Bool) (p : Plane) :
    ((Finset.filter (fun t => plane t = some p) (roots b (size p))).card : ℝ) /
      (roots b (size p)).card = (planeWeight p : ℝ) / a (size p) := by
  have e : {t : Tree // t.legal ∧ t.rootIs b ∧ plane t = some p} =
      ↥((roots b (size p)).filter (fun t => plane t = some p)) := by
    congr 1
    funext t
    simp only [Finset.mem_filter,mem_roots]
    apply propext
    constructor
    · rintro ⟨hl,hr,he⟩
      obtain ⟨q,d,rfl⟩ := represent _ _ hl hr
      rw [(dec_valid _ _ _).2] at he
      cases he
      exact ⟨⟨⟨hl,dec_size _ _ _⟩,hr⟩,(dec_valid _ _ _).2⟩
    · exact fun h => ⟨h.1.1.1,h.1.2,h.2⟩
  rw [← decoration_count b p,e,Nat.card_eq_fintype_card,Fintype.card_coe,card_roots]

theorem root_half (n : ℕ) (hn : 0 < n) (b : Bool) :
    ((roots b n).card : ℝ) / (trees n).card = 1/2 := by
  rw [card_roots,card_trees n hn]
  have := ha.toRec.pos hn
  field_simp

theorem prefix_real (p : State) :
    μ.real {w | p.acceptsStop (record w)} = State.value 1 p := by
  rw [record_law]
  simp only [State.value,State.inside,charge,mul_one,Stop.restrict,Stop.mass]

theorem conditional_move (p : State) (h : ¬ doneAt p.path) (m : Move p.label) :
    0 < μ.real {w | p.acceptsStop (record w)} ∧
    μ.real {w | (p.push h m).acceptsStop (record w)} /
      μ.real {w | p.acceptsStop (record w)} = m.weight 1 := by
  rw [prefix_real,prefix_real]
  refine ⟨?_, prefix_conditional p h m⟩
  rw [prefix_mass,State.stake,mul_one]
  exact div_pos (pow_pos ratio_root.1 _) (by norm_num)

theorem move_model {b : Bool} (m : Move b) :
    (m.side = nil ∧ m.weight 1 = (1 * offspring 1 / 1) / omegaPlane 1) ∨
    (∃ c p, ∃ d : choices p, decorate c p d = m.side ∧
      (m.dir = false → c = !b) ∧
      m.weight 1 = (2 * offspring 2 / 2) / omegaPlane 2 * ordinary p) := by
  by_cases h : m.side = nil
  · left
    refine ⟨h,?_⟩
    simpa [perDecoration,Move.weight,h,count] using local_weights.2.1.symm
  right
  obtain ⟨c,hc⟩ : ∃ c, m.side.rootIs c := by
    cases e : m.side with
    | nil => contradiction
    | node => exact ⟨_,rfl⟩
  obtain ⟨p,d,he⟩ := represent c _ m.ok hc
  refine ⟨c,p,d,he,?_,?_⟩
  · intro hd
    have hh := m.rule
    simp only [hd,Bool.false_eq_true,if_false] at hh
    cases e : m.side <;> rw [e] at hc hh <;> cases b <;> cases c <;> simp_all [accepts,rootIs]
  · rw [show (2:ℝ) * offspring 2 / 2 = offspring 2 by ring]
    rw [Move.weight,← he,dec_size,mul_one]
    exact (spine_mass p).1.symm

theorem conditioned (b : Bool) (P : Stop → Prop) :
    μ.real {w | P (hd (some b) w).val} =
      oldEvent (fun s : S b => P s.val) := by
  let E := {s : Block (some b) | P s.val}
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  change μ.real (hd (some b) ⁻¹' E) = _
  rw [Measure.real,← Measure.map_apply (hd_meas _) hE,hd_map,
    PMF.toMeasure_apply _ hE,ENNReal.tsum_toReal_eq]
  · let e : Block (some b) ≃ S b :=
      ⟨fun s => ⟨s.val,s.property b rfl⟩,
       fun s => ⟨s.val, by simp [fits,s.property]⟩,fun _ => rfl,fun _ => rfl⟩
    unfold oldEvent
    rw [← e.tsum_eq]
    apply tsum_congr
    intro s
    by_cases hp : P s.val
    · rw [Set.indicator_of_mem (show s ∈ E from hp)]
      change (ENNReal.ofReal (weight s)).toReal = _
      rw [ENNReal.toReal_ofReal (weight_nn _)]
      simp [hp,e,weight,scale]
    · simp [Set.indicator,E,hp,e]
  · intro s
    unfold Set.indicator
    split
    · exact ENNReal.ofReal_ne_top
    · simp

theorem witness_tail (b : Bool) (k : ℕ) :
    μ.real {w | k < (hd (some b) w).val.path.length} ≤ 2 * (1-ρ)^k := by
  rw [conditioned b (fun s => k < s.path.length)]
  exact step_tail b k

theorem seam_test (s : Stop) (w : Ω) :
    cap 2 (tree 1 (some s.label) w) ≠ cap 2 (node s.label nil nil) := by
  intro h
  have e := exact_side _ _ 2 (by simp [count] : (node s.label nil nil).count < 2) h.symm
  have hc := congrArg Tree.count e
  have H := minimum_cost _ (hd (some s.label) w).val.first.1
  simp only [tree,count_plug,count] at hc
  omega

end
end P306.Revision.Spine
