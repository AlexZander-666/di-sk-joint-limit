import Sampling

namespace P306.Revision.Spine
open P306.Tree MeasureTheory Filter Topology
open scoped Classical
noncomputable section
local notation "ρ" => (3 - 2 * Real.sqrt 2)

theorem here (i : Sign) (p : State) (hi : fits i (topLabel p.path p.label)) :
    μ.real {w | p.acceptsStop (hd i w).val} = ρ ^ cost p.path / scale i := by
  cases i with
  | none =>
    change μ.real {w | p.acceptsStop (record w)} = _
    rw [prefix_real,prefix_mass]
    simp [scale,State.stake]
  | some b =>
    have hp : ∀ s : Stop, p.acceptsStop s → topLabel s.path s.label = b := by
      rintro s ⟨xs,hx,hs⟩
      rw [hx]
      have hy := hi b rfl
      cases e : p.path with
      | nil => rw [e] at hy; exact hs.trans hy
      | cons f fs => rw [e] at hy; exact hy
    rw [conditioned b p.acceptsStop,oldEvent]
    refine (tsum_subtype (s:={s : Stop | topLabel s.path s.label = b}) (f:=fun s : Stop => if p.acceptsStop s then 2 * s.mass else 0)).trans ?_
    have eq : (∑' s : Stop, {s : Stop | topLabel s.path s.label = b}.indicator
        (fun s => if p.acceptsStop s then 2 * s.mass else 0) s) = 2 * State.value 1 p := by
      rw [State.value,← tsum_mul_left]
      apply tsum_congr
      intro s
      by_cases h : p.acceptsStop s
      · simp [Set.indicator,h,hp s h,State.inside,charge,Stop.mass]
      · simp [Set.indicator,h,State.inside]
    refine eq.trans ?_
    rw [prefix_mass]
    simp [State.stake,scale]; ring

/-- A finite list of complete records, followed by any reachable state,
including the empty state in the next block. -/
def linked : Sign → List Stop → State → Prop
  | i,[],p => fits i (topLabel p.path p.label)
  | i,s::ss,p => fits i (topLabel s.path s.label) ∧ linked (some s.label) ss p

def cylinder : Sign → List Stop → State → Set Ω
  | i,[],p => {w | p.acceptsStop (hd i w).val}
  | i,s::ss,p => {w | (hd i w).val = s ∧ tl w ∈ cylinder (some s.label) ss p}

def expense (ss : List Stop) (p : State) := (ss.map (fun s => cost s.path)).sum + cost p.path

theorem cylinder_meas (i : Sign) (ss : List Stop) (p : State) :
    MeasurableSet (cylinder i ss p) := by
  induction ss generalizing i with
  | nil =>
    exact hd_meas i (Set.to_countable {s : Block i | p.acceptsStop s.val}).measurableSet
  | cons s ss ih =>
    exact (hd_meas i (Set.to_countable {x : Block i | x.val = s}).measurableSet).inter
      (tl_meas (ih _))

theorem cylinder_law (i : Sign) (ss : List Stop) (p : State) (h : linked i ss p) :
    μ.real (cylinder i ss p) = ρ ^ expense ss p / scale i := by
  induction ss generalizing i with
  | nil => simpa [cylinder,expense] using here i p h
  | cons s ss ih =>
    let x : Block i := ⟨s,h.1⟩
    have e : cylinder i (s::ss) p =
        {w | hd i w = x ∧ tl w ∈ cylinder (some s.label) ss p} := by
      ext w
      simp [cylinder,x,Subtype.ext_iff]
    rw [e,head_tail i x (cylinder_meas _ _ _),ih _ h.2]
    simp only [expense,List.map_cons,List.sum_cons,weight,x,Stop.mass,
      scale,reduceCtorEq,if_false,Nat.add_assoc,pow_add]
    ring

theorem linked_next (i : Sign) (ss : List Stop) (p : State) (h : linked i ss p)
    (hn : ¬doneAt p.path) (m : Move p.label) : linked i ss (p.push hn m) := by
  induction ss generalizing i with
  | nil =>
    have he : topLabel (p.push hn m).path (p.push hn m).label = topLabel p.path p.label := by
      simp only [State.push]
      cases p.path <;> rfl
    rw [linked,he]; exact h
  | cons s ss ih => exact ⟨h.1,ih _ h.2⟩

theorem after_history (i : Sign) (ss : List Stop) (p : State) (h : linked i ss p)
    (hn : ¬doneAt p.path) (m : Move p.label) :
    cylinder i ss (p.push hn m) ⊆ cylinder i ss p ∧
    0 < μ.real (cylinder i ss p) ∧
    μ.real (cylinder i ss (p.push hn m)) / μ.real (cylinder i ss p) = m.weight 1 := by
  have hpos := pow_pos ratio_root.1 (expense ss p)
  have hscale := scale_pos i
  rw [cylinder_law _ _ _ h,cylinder_law _ _ _ (linked_next _ _ _ h hn m)]
  refine ⟨?_,div_pos hpos hscale,?_⟩
  · clear h hpos hscale
    induction ss generalizing i with
    | nil => exact fun w hw => State.parent p hn m _ hw
    | cons s ss ih => exact fun w hw => ⟨hw.1, ih _ hw.2⟩
  · have e : expense ss (p.push hn m) = expense ss p + (1+m.side.count) := by
      simp [expense,State.push,cost_append,cost,Move.frame,Nat.add_assoc]
    rw [e,pow_add,Move.weight,mul_one]
    field_simp

theorem fair (b : Bool) :
    μ.real {w | topLabel (record w).path (record w).label = b} = 1/2 := by
  have h := prefix_real (State.start b)
  rw [Renewal.start_value] at h
  simpa [State.start,State.acceptsStop] using h

theorem records_meas : Measurable record :=
  measurable_subtype_coe.comp (hd_meas none)

theorem seen_law (E : Set Result) :
    μ.real {w | (record w).seen ∈ E} = Stop.law E :=
  record_law (fun s => s.seen ∈ E)

theorem visible_full (w : Ω) :
    ∀ᶠ k : ℕ in atTop, ∀ u : Tree, u.legal → cap k u = view k none w →
      u.X = (record w).seen := by
  filter_upwards [eventually_gt_atTop (cost (record w).path)] with k hk
  obtain ⟨t,hl,hr,e⟩ := compatibility k w hk
  exact fun u hu he => determined _ t u k hk hl hr hu (e.trans he.symm)

end
end P306.Revision.Spine
