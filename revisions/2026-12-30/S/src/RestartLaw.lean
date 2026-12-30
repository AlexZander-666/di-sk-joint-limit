import Theorem

namespace P306.Revision
open P306.Tree P306.Renewal Finset
open scoped Classical
noncomputable section
variable {b : Bool}

/-- Preserve the first move as part of the observable, including the child's sign. -/
def begins (s : S b) (m : Move b) : Prop :=
  ∃ fs, s.val.path = m.frame :: fs ∧ topLabel fs s.val.label = m.next

theorem first_move {s : S b} {x : Joint b} (hc : covers s x) (m : Move b) :
    begins s m ↔ x.1 = m := by
  obtain ⟨u, e, h⟩ := hc
  have ne : s.val.path ≠ [] := by
    intro he
    have h₀ := s.val.first.1
    simp [he, doneAt, hits] at h₀
  cases hs : s.val.path with
  | nil => contradiction
  | cons f fs =>
    rw [hs, List.cons_append, List.cons.injEq] at e
    have hl : topLabel fs s.val.label = x.1.next := by
      rw [← x.2.property, e.2, ← h]
      cases fs <;> rfl
    constructor
    · rintro ⟨gs,hg,hc⟩
      rw [hs, List.cons.injEq] at hg
      have hf := e.1.trans hg.1
      rw [← hg.2] at hc
      have he := hl.symm.trans hc
      have inj (a d : Move b) (h₁ : a.frame = d.frame) (h₂ : a.next = d.next) : a = d := by
        cases a
        cases d
        simp only [Move.frame, Frame.mk.injEq] at h₁
        simp only at h₂
        grind
      exact inj _ _ hf he
    · rintro rfl
      exact ⟨fs, by rw [hs, e.1], hl⟩

def oldEvent (A : S b → Prop) :=
  ∑' s : S b, if A s then 2 * s.val.mass else 0

def newEvent (B : Joint b → Prop) :=
  ∑' x : Joint b, if B x then mass x else 0

theorem lift_le (A : S b → Prop) (B : Joint b → Prop)
    (step : ∀ (s : S b) (x : Joint b), covers s x → A s → B x) :
    oldEvent A ≤ newEvent B := by
  apply Real.tsum_le_of_sum_le (Renewal.event_nonneg (fun t : S b =>
    mul_nonneg (by norm_num) (Stop.mass_nonneg t.val)) A)
  intro F
  rw [← sum_filter]
  let T := F.filter A
  have hs : ∀ t ∈ T, Summable (area t) := fun _ _ => area_sum _
  refine (sum_le_sum (s:=T) (fun t _ => area_lower t)).trans ?_
  rw [← Summable.tsum_finsetSum hs]
  apply Summable.tsum_le_tsum _ (summable_sum hs)
    (Renewal.event_sum (joint_total b).summable B)
  intro x
  by_cases h : ∃ t ∈ T, covers t x
  · obtain ⟨t,ht,hc⟩ := h
    rw [sum_eq_single_of_mem t ht]
    · rw [if_pos (step t x hc (mem_filter.mp ht).2), area, if_pos hc]
    · intro u _ hu
      exact if_neg (fun hc' => hu (Renewal.unique hc' hc))
  · push Not at h
    rw [sum_eq_zero (fun u hu => show area u x = 0 from if_neg (h u hu))]
    exact Renewal.event_nonneg nonneg B x

theorem partition {ι : Type} (w : ι → ℝ) (hw : HasSum w 1) (A C : ι → Prop) (hc : ∀ i, C i ↔ ¬ A i) :
    (∑' i, if A i then w i else 0) + (∑' i, if C i then w i else 0) = 1 := by
  rw [← (Renewal.event_sum hw.summable A).tsum_add
    (Renewal.event_sum hw.summable C), ← hw.tsum_eq]
  apply tsum_congr
  intro i
  by_cases h : A i <;> simp [hc, h]

theorem lift_eq (A : S b → Prop) (B : Joint b → Prop)
    (step : ∀ (s : S b) (x : Joint b), covers s x → (A s ↔ B x)) :
    oldEvent A = newEvent B := by
  have h₁ : oldEvent A + oldEvent (fun s => ¬ A s) = 1 := partition _ (total b) A _ (fun _ => Iff.rfl)
  have h₂ : newEvent B + newEvent (fun x => ¬ B x) = 1 := partition _ (joint_total b) B _ (fun _ => Iff.rfl)
  have h₃ := lift_le A B (fun s x h => (step s x h).mp)
  have h₄ := lift_le (fun s => ¬ A s) (fun x => ¬ B x)
    (fun s x h => mt (step s x h).mpr)
  linarith only [h₁,h₂,h₃,h₄]

/-- A fresh draw depends on the move only through its prescribed sign. -/
theorem fresh (m : Move b) (B : Joint b → Prop) :
    newEvent (fun x => x.1 = m ∧ B x) =
      m.weight 1 * ∑' t : S m.next, if B ⟨m,t⟩ then 2 * t.val.mass else 0 := by
  unfold newEvent
  rw [(Renewal.event_sum (joint_total b).summable (fun x => x.1 = m ∧ B x)).tsum_sigma]
  rw [tsum_eq_single m]
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro t
    by_cases h : B ⟨m,t⟩ <;> simp [h, mass]
  · intro u hu
    simp [hu]

theorem fixed_move (m : Move b) (E : Set Result) :
    oldEvent (fun s => begins s m ∧ s.val.seen ∈ E) =
      m.weight 1 * ∑' t : S m.next,
        if (m.frame.put (Query.fill t.val)).X ∈ E then 2 * t.val.mass else 0 := by
  refine (lift_eq _ (fun x => x.1 = m ∧ seen x ∈ E) ?_).trans
    (fresh m (fun x => seen x ∈ E))
  intro s x hc
  rw [first_move hc m, seen_of_covers hc]

theorem move_probability (m : Move b) :
    oldEvent (fun s => begins s m) = m.weight 1 ∧ 0 < m.weight 1 := by
  constructor
  · simpa only [Set.mem_univ, and_true, if_true, (total m.next).tsum_eq, mul_one]
      using fixed_move m Set.univ
  · exact pow_pos (mul_pos ratio_root.1 one_pos) _

theorem conditional_parent (m : Move b) (E : Set Result) :
    oldEvent (fun s => begins s m ∧ s.val.seen ∈ E) / oldEvent (fun s => begins s m) =
      ∑' t : S m.next,
        if (m.frame.put (Query.fill t.val)).X ∈ E then 2 * t.val.mass else 0 := by
  rw [fixed_move, (move_probability m).1, mul_div_cancel_left₀ _ (move_probability m).2.ne']

theorem fresh_type (m : Move b) (t : S m.next) (H : ℕ) :
    doneAt t.val.path ∧ neg (Query.fill t.val) ∧
    Query.kind H (Query.fill t.val) = .mixed m.next :=
  ⟨t.val.first.1, Query.fill_neg _, Query.fill_kind _ _⟩
end
end P306.Revision
