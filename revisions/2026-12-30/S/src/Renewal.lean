import Convergence

/-! §7. Remove the first move from a stopped prefix. The remaining path is a
valid state, possibly unfinished. Its stopped extensions carry at least its
stake by State.recover. Distinct first stops accept disjoint extensions,
and normalization turns this inequality into equality for every event. -/
namespace P306
open P306.Tree Finset
open scoped Classical
noncomputable section
local notation "ρ" => (3 - 2 * Real.sqrt 2)

abbrev S (b : Bool) := {s : Stop // topLabel s.path s.label = b}

namespace Renewal

def V (b : Bool) (E : Set Result) : ℝ :=
  ∑' t : S b, if t.val.seen ∈ E then 2 * t.val.mass else 0

theorem state_lower (p : State) : State.stake 1 p ≤ State.value 1 p := by
  have hq : 0 ≤ 1-ρ := by linarith [ratio_root.2.1]
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one hq (sub_lt_self 1 ratio_root.1)
  have lim := tendsto_const_nhds (x:=State.stake 1 p) |>.mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=p.holes)).mul t))
  apply le_of_tendsto lim (Filter.Eventually.of_forall ?_) |>.trans' _
  · intro k
    simpa only [gf_one, sub_self, zero_div, zero_add] using
      State.recover wins zero_le_one le_rfl k p
  · simp

theorem start_value (b : Bool) : State.value 1 (State.start b) = 1 / 2 := by
  have h (d : Bool) : 1 / 2 ≤ State.value 1 (State.start d) := by
    simpa [State.stake, State.start, cost] using state_lower (State.start d)
  have e : State.value 1 (State.start false) + State.value 1 (State.start true) = 1 := by
    refine (State.initial zero_le_one le_rfl).trans ?_
    simpa only [charge, mul_one, Stop.mass] using stop_total
  cases b <;> linarith [h false, h true]

theorem total (b : Bool) : HasSum (fun t : S b => 2 * t.val.mass) 1 := by
  have h : HasSum (State.inside 1 (State.start b)) (1/2) := by
    rw [← start_value b]
    exact (State.inside_sum zero_le_one le_rfl _).hasSum
  have hz : ∀ s : Stop, s ∉ Set.range (fun t : S b => t.val) →
      State.inside 1 (State.start b) s = 0 := by
    intro s hn
    have ne : topLabel s.path s.label ≠ b := fun he => hn ⟨⟨s,he⟩,rfl⟩
    simp [State.inside, State.start, State.acceptsStop, ne]
  have hs := (Subtype.coe_injective.hasSum_iff hz).mpr h
  have ht := hs.mul_left 2
  rw [show (2:ℝ)*(1/2) = 1 by norm_num] at ht
  apply ht.congr_fun
  intro t
  simp [State.inside, State.start, State.acceptsStop, t.property, charge, Stop.mass]

abbrev Joint (b : Bool) := Σ m : Move b, S m.next

variable {b : Bool}

def mass (x : Joint b) : ℝ := x.1.weight 1 * (2 * x.2.val.mass)
def seen (x : Joint b) : Result :=
  (x.1.frame.put (plug x.2.val.path (node x.2.val.label nil nil))).X

theorem nonneg (x : Joint b) : 0 ≤ mass x :=
  mul_nonneg (Move.weight_nonneg zero_le_one _) (mul_nonneg (by norm_num) (Stop.mass_nonneg _))

theorem joint_total (b : Bool) : HasSum (mass (b:=b)) 1 := by
  have hl : ∀ m : Move b, HasSum (fun t : S m.next => mass ⟨m,t⟩) (m.weight 1) := by
    intro m
    simpa only [mass, mul_one] using (total m.next).mul_left (m.weight 1)
  apply (State.wtotal b).sigma_of_hasSum hl
  exact (summable_sigma_of_nonneg nonneg).mpr ⟨fun m => (hl m).summable,
    by simpa only [fun m => (hl m).tsum_eq] using (State.wtotal b).summable⟩

private theorem root_plug {x : Tree} {c : Bool} (fs : List Frame) (hr : x.rootIs c) :
    (plug fs x).rootIs (topLabel fs c) := by
  cases fs with
  | nil => exact hr
  | cons f fs => simp only [plug, topLabel, Frame.put]; split <;> rfl

private theorem done_cons (f : Frame) {fs : List Frame} (h : doneAt fs) :
    doneAt (f :: fs) := by
  have aux (d : Bool) (hh : hits d fs) : hits d (f :: fs) := by
    obtain ⟨g,hg,hg'⟩ := hh
    exact ⟨g, List.mem_cons_of_mem _ hg, hg'⟩
  exact ⟨aux false h.1, aux true h.2⟩

private theorem decompose (s : S b) :
    ∃ (m : Move b) (p : State), s.val.path = m.frame :: p.path ∧
      s.val.label = p.label ∧ topLabel p.path p.label = m.next := by
  obtain ⟨⟨fs,c,first,valid⟩,eq⟩ := s
  cases fs with
  | nil => simp [firstStop, doneAt, hits] at first
  | cons f fs =>
    obtain ⟨d,dir,side⟩ := f
    change d = b at eq
    subst d
    have early : ∀ a u, fs = a ++ u → doneAt a → u = [] := by
      intro a u e h
      exact first.2 (⟨b,dir,side⟩ :: a) u (by rw [e]; rfl) (done_cons _ h)
    have ok : ∀ x : Tree, x.legal → x.rootIs c → (plug fs x).legal := by
      intro x hx hr
      have h := valid x hx hr
      cases dir <;> simp [plug, Frame.put, legal] at h <;> tauto
    let p : State := ⟨fs,c,ok,early⟩
    let u := node c nil nil
    have hu : u.rootIs c := rfl
    have h := valid u (by simp [u, legal, accepts]) hu
    have hd : side.legal ∧ (if dir then topLabel fs c ≠ b else side.accepts b) := by
      cases dir
      · simp [plug, Frame.put, legal] at h
        exact ⟨h.2.1,h.2.2⟩
      · simp [plug, Frame.put, legal] at h
        have he := root_plug fs hu
        refine ⟨h.1, ?_⟩
        have hv := h.2.2
        cases ex : plug fs u <;> rw [ex] at he hv <;> simp [rootIs, accepts] at he hv ⊢
        exact he ▸ hv
    exact ⟨⟨dir,side,topLabel fs c,hd.1,hd.2⟩,p,rfl,rfl,rfl⟩

def covers (s : S b) (x : Joint b) : Prop :=
  ∃ xs, x.1.frame :: x.2.val.path = s.val.path ++ xs ∧
    topLabel xs x.2.val.label = s.val.label

theorem unique {s t : S b} {x : Joint b} (hs : covers s x) (ht : covers t x) : s = t := by
  obtain ⟨xs,es,hs⟩ := hs
  obtain ⟨ys,et,ht⟩ := ht
  have eq := es.symm.trans et
  have e : s.val.path = t.val.path := by
    rcases List.append_eq_append_iff.mp eq with ⟨as',he,_⟩ | ⟨bs,he,_⟩
    · have h := t.val.first.2 _ _ he s.val.first.1
      simpa [h] using he.symm
    · have h := s.val.first.2 _ _ he t.val.first.1
      simpa [h] using he
  rw [e] at eq
  have hxy := List.append_cancel_left eq
  subst ys
  have eqL := hs.symm.trans ht
  apply Subtype.ext
  have extS : ∀ p q : Stop, p.path = q.path → p.label = q.label → p = q := by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩; simp; tauto
  exact extS _ _ e eqL

theorem seen_of_covers {s : S b} {x : Joint b} (h : covers s x) : seen x = s.val.seen := by
  obtain ⟨xs,e,_⟩ := h
  let z := node x.2.val.label nil nil
  have hl : z.legal := by simp [z, legal, accepts]
  have hr : z.rootIs x.2.val.label := rfl
  have htop : (plug x.2.val.path z).rootIs x.1.next := by
    simpa only [x.2.property] using root_plug x.2.val.path hr
  have hnil : ¬ doneAt (State.start b).path := by simp [State.start, doneAt, hits]
  have hv : (plug (x.1.frame :: x.2.val.path) z).legal :=
    ((State.start b).push hnil x.1).valid _ (x.2.val.valid z hl hr) htop
  change (plug (x.1.frame :: x.2.val.path) z).X = _
  rw [e, plug_append] at hv ⊢
  exact same_vector _ _ _ s.val.first.1 hv
    (s.val.valid _ (by simp [legal, accepts]) (by simp [rootIs]))

def area (s : S b) (x : Joint b) := if covers s x then mass x else 0

theorem area_nonneg (s : S b) (x : Joint b) : 0 ≤ area s x := by
  unfold area
  split
  · exact nonneg x
  · exact le_rfl

theorem area_sum (s : S b) : Summable (area s) := by
  apply (joint_total b).summable.of_nonneg_of_le (area_nonneg s)
  intro x
  unfold area
  split
  · exact le_rfl
  · exact nonneg x

theorem area_lower (s : S b) : 2 * s.val.mass ≤ ∑' x, area s x := by
  obtain ⟨m,p,hfs,hc0,ht⟩ := decompose s
  have hmul : 2 * s.val.mass = (m.weight 1 * 2) * State.stake 1 p := by
    simp only [Stop.mass, hfs, cost, Move.frame, Move.weight, State.stake, mul_one, pow_add]
    ring
  rw [hmul]
  refine (mul_le_mul_of_nonneg_left (state_lower p)
    (mul_nonneg (Move.weight_nonneg zero_le_one m) (by norm_num))).trans ?_
  have hz : ∀ t : Stop, t ∉ Set.range (fun u : S m.next => u.val) →
      State.inside 1 p t = 0 := by
    intro t hn
    apply if_neg
    rintro ⟨ys,he,hy⟩
    apply hn
    refine ⟨⟨t,?_⟩,rfl⟩
    rw [he, ← ht, ← hy]
    cases p.path <;> rfl
  have hi : HasSum (fun t : S m.next => State.inside 1 p t.val) (State.value 1 p) :=
    (Subtype.coe_injective.hasSum_iff hz).mpr (State.inside_sum zero_le_one le_rfl p).hasSum
  have hh := hi.mul_left (m.weight 1 * 2)
  rw [← hh.tsum_eq]
  apply Summable.tsum_le_tsum_of_inj (fun t => (⟨m,t⟩ : Joint b)) (sigma_mk_injective (β:=fun u : Move b => S u.next) (i:=m))
    (fun x _ => area_nonneg _ x) _ hh.summable (area_sum s)
  intro t
  unfold State.inside
  split
  next he =>
    obtain ⟨ys,he,hy⟩ := he
    have hc : covers s ⟨m,t⟩ := ⟨ys,by simp [hfs,he],by simpa only [hc0] using hy⟩
    rw [area, if_pos hc]
    simp only [mass, Stop.mass, charge, mul_one, mul_assoc, le_refl]
  next => rw [mul_zero]; exact area_nonneg _ _

theorem restrict_eq (b : Bool) (E : Set Result) :
    2 * ∑' t : Stop, Stop.restrict (fun t => topLabel t.path t.label = b ∧ t.seen ∈ E) t =
    V b E := by
  let f := Stop.restrict (fun t => topLabel t.path t.label = b ∧ t.seen ∈ E)
  have hz : ∀ t : Stop, t ∉ Set.range (fun u : S b => u.val) → f t = 0 := by
    intro t ht
    exact if_neg (fun he => ht ⟨⟨t,he.1⟩,rfl⟩)
  have h := (Subtype.coe_injective.hasSum_iff hz).mpr (Stop.rsum _).hasSum
  apply HasSum.tsum_eq _ |>.symm
  apply (h.mul_left 2).congr_fun
  intro t
  simp [f, Stop.restrict, t.property, mul_ite]

theorem V_univ (b : Bool) : V b Set.univ = 1 := by
  simpa only [V,Set.mem_univ, if_true] using (total b).tsum_eq

theorem event_sum {ι : Type} {w : ι → ℝ} (hs : Summable w) (P : ι → Prop) :
    Summable (fun i => if P i then w i else 0) := by
  refine (hs.indicator {i | P i}).congr ?_
  intro i
  by_cases hi : P i <;> simp [hi]

theorem event_nonneg {ι : Type} {w : ι → ℝ} (hn : ∀ i, 0 ≤ w i) (P : ι → Prop) (i : ι) :
    0 ≤ (if P i then w i else 0) := by split <;> simp [hn]

theorem event_compl {ι : Type} {w : ι → ℝ} (hs : HasSum w 1) (f : ι → Result)
    (E E' : Set Result) (hp : ∀ x, x ∈ E' ↔ x ∉ E) :
    (∑' i, if f i ∈ E then w i else 0) + (∑' i, if f i ∈ E' then w i else 0) = 1 := by
  rw [← (event_sum hs.summable (fun i => f i ∈ E)).tsum_add
    (event_sum hs.summable (fun i => f i ∈ E')), ← hs.tsum_eq]
  apply tsum_congr
  intro i
  by_cases h : f i ∈ E <;> simp [hp,h]

def updated (b : Bool) (E : Set Result) :=
  ∑' x : Joint b, if seen x ∈ E then mass x else 0

theorem dominated (b : Bool) (E : Set Result) : V b E ≤ updated b E := by
  unfold V
  apply Real.tsum_le_of_sum_le (event_nonneg (fun t : S b =>
    mul_nonneg (by norm_num) (Stop.mass_nonneg t.val)) (fun t => t.val.seen ∈ E))
  intro F
  rw [← sum_filter]
  let T := F.filter (fun t => t.val.seen ∈ E)
  have hs : ∀ t ∈ T, Summable (area t) := fun _ _ => area_sum _
  refine (sum_le_sum (s:=T) (fun t _ => area_lower t)).trans ?_
  rw [← Summable.tsum_finsetSum hs]
  apply Summable.tsum_le_tsum _ (summable_sum hs)
    (event_sum (joint_total b).summable (fun x => seen x ∈ E))
  intro x
  by_cases h : ∃ t ∈ T, covers t x
  · obtain ⟨t,ht,hc⟩ := h
    rw [sum_eq_single_of_mem t ht]
    · have he : seen x ∈ E := (seen_of_covers hc).symm ▸ (mem_filter.mp ht).2
      rw [if_pos he, area, if_pos hc]
    · intro u _ hu
      exact if_neg (fun hc' => hu (unique hc' hc))
  · push Not at h
    rw [sum_eq_zero (fun u hu => show area u x = 0 from if_neg (h u hu))]
    exact event_nonneg nonneg (fun y => seen y ∈ E) x

theorem renewal (b : Bool) (E : Set Result) : V b E = updated b E := by
  have h1 : V b E + V b Eᶜ = 1 := event_compl (total b) (fun t => t.val.seen) E Eᶜ (fun _ => Iff.rfl)
  have h2 : updated b E + updated b Eᶜ = 1 := event_compl (joint_total b) seen E Eᶜ (fun _ => Iff.rfl)
  linarith only [h1,h2,dominated b E,dominated b Eᶜ]

theorem restart (b : Bool) (E : Set Result) :
    2 * ∑' t : Stop, Stop.restrict (fun t => topLabel t.path t.label = b ∧ t.seen ∈ E) t =
      ∑' m : Move b, ∑' t : S m.next,
        if (m.frame.put (plug t.val.path (node t.val.label nil nil))).X ∈ E
        then m.weight 1 * (2 * t.val.mass) else 0 := by
  rw [restrict_eq, renewal]
  exact (event_sum (joint_total b).summable (fun x => seen x ∈ E)).tsum_sigma

end Renewal
end
end P306
