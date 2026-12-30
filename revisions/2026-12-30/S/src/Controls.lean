import Figure
namespace P306.Revision
open P306.Tree P306.Renewal
open scoped Classical
noncomputable section

/-- The child in the original canonical representative is not a fresh draw.
The count-three event has positive probability at the specified first move. -/
def smallOriginal (s : S true) : Prop :=
  begins s m₁ ∧ (plug s.val.path.tail (node s.val.label nil nil)).count = 3

theorem original_positive :
    0 < oldEvent smallOriginal / oldEvent (fun s => begins s m₁) := by
  apply div_pos _ (by rw [(move_probability m₁).1]; exact (move_probability m₁).2)
  let s : S true := ⟨figure,rfl⟩
  have h : smallOriginal s := ⟨⟨[m₂.frame],rfl,rfl⟩,rfl⟩
  apply lt_of_lt_of_le _ ((Renewal.event_sum (total true).summable smallOriginal).le_tsum s
    (fun t _ => Renewal.event_nonneg (fun v : S true =>
      mul_nonneg (by norm_num) (Stop.mass_nonneg v.val)) smallOriginal t))
  rw [if_pos h]
  exact mul_pos (by norm_num) (div_pos (pow_pos ratio_root.1 _) (by norm_num))

theorem witness_cost (fs : List Frame) (d : Bool) (h : hits d fs) : 2 ≤ cost fs := by
  induction fs with
  | nil => simp [hits] at h
  | cons f fs ih =>
    obtain ⟨g,hg,hd,hn⟩ := h
    rw [cost]
    rcases List.mem_cons.mp hg with rfl|hm
    · have hh : 0 < g.side.count := by
        cases e : g.side with
        | nil => rw [e] at hn; contradiction
        | node => simp only [count]; omega
      omega
    · have := ih ⟨g,hm,hd,hn⟩
      omega

theorem minimum_cost (fs : List Frame) (h : doneAt fs) : 4 ≤ cost fs := by
  induction fs with
  | nil => simp [doneAt,hits] at h
  | cons f fs ih =>
    rw [cost]
    by_cases hn : neg f.side
    · have hd : hits f.dir (f::fs) := by cases f.dir; exact h.1; exact h.2
      obtain ⟨g,hg,hd',hneg⟩ := hd
      rcases List.mem_cons.mp hg with rfl|hm
      · contradiction
      have hw := witness_cost fs f.dir ⟨g,hm,hd',hneg⟩
      have hh : 0 < f.side.count := by
        cases e : f.side with
        | nil => rw [e] at hn; contradiction
        | node => simp only [count]; omega
      omega
    · have keep (d : Bool) (hh : hits d (f::fs)) : hits d fs := by
        obtain ⟨g,hg,he,hg'⟩ := hh
        rcases List.mem_cons.mp hg with rfl|hm
        · contradiction
        · exact ⟨g,hm,he,hg'⟩
      have := ih ⟨keep _ h.1, keep _ h.2⟩
      omega

theorem fresh_size (s : Stop) : 5 ≤ (Query.fill s).count := by
  have := minimum_cost _ s.first.1
  rw [Query.fill,count_plug]
  simp only [count]
  omega

theorem restart_distinction :
    0 < oldEvent smallOriginal / oldEvent (fun s => begins s m₁) ∧
    (∑' t : S m₁.next, if (Query.fill t.val).count = 3 then 2 * t.val.mass else 0) = 0 := by
  refine ⟨original_positive,?_⟩
  rw [← tsum_zero (α:=ℝ) (β:=S m₁.next)]
  apply tsum_congr
  intro t
  have hn : (Query.fill t.val).count ≠ 3 := by have := fresh_size t.val; omega
  simp [hn]

/-- Dropping the strict size test entirely admits two different first stops. -/
def cTree := node false minusLeaf plusLeaf
def gTree := node true minusLeaf minusLeaf
def badLeft : List Frame := [⟨false,false,gTree⟩,⟨false,true,minusLeaf⟩]
def badRight : List Frame := [⟨false,true,cTree⟩,⟨true,false,minusLeaf⟩]

theorem collision :
    firstStop badLeft ∧ firstStop badRight ∧ badLeft ≠ badRight ∧
    cost badLeft = 6 ∧ cost badRight = 6 ∧
    plug badLeft plusLeaf = plug badRight minusLeaf ∧
    (plug badLeft plusLeaf).legal ∧ (plug badLeft plusLeaf).count = 7 := by
  refine ⟨two_steps _ _ ?_, two_steps _ _ ?_, by decide, rfl,rfl,rfl,?_,rfl⟩ <;>
    simp [badLeft,plug,Frame.put,cTree,gTree,minusLeaf,plusLeaf,doneAt,hits,neg,legal,accepts]

/-- Equality is allocated to the remainder. No failure of uniqueness at equality is asserted. -/
theorem longer_not_first :
    doneAt [m₁.frame,m₂.frame,m₃.frame] ∧ ¬ firstStop [m₁.frame,m₂.frame,m₃.frame] := by
  refine ⟨?_,fun h => ?_⟩
  · simp [doneAt,hits,m₁,m₂,m₃,Move.frame,neg,minusLeaf]
  · have h' := h.2 figure.path [m₃.frame] rfl figure.first.1
    contradiction

end
end P306.Revision
