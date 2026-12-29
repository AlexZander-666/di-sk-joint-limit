import Factor
import Renewal
namespace P306.Query
open P306.Tree
open scoped Classical
noncomputable section

def fill (s : Stop) := plug s.path (node s.label nil nil)

theorem fill_legal (s : Stop) : (fill s).legal :=
  s.valid _ (by simp [legal,Tree.accepts]) (by simp [rootIs])

theorem fill_root {b : Bool} (s : S b) : (fill s.val).rootIs b := by
  obtain ⟨s,rfl⟩ := s
  change (fill s).rootIs (topLabel s.path s.label)
  unfold fill
  cases s.path with
  | nil => rfl
  | cons f fs =>
    simp only [plug, Frame.put, topLabel]
    split <;> rfl

theorem fill_neg (s : Stop) : neg (fill s) := by
  have aux (fs : List Frame) (h : hits false fs) (x : Tree) : neg (plug fs x) := by
    induction fs with
    | nil => simp [hits] at h
    | cons f fs ih =>
      obtain ⟨g,hg,hd,hn⟩ := h
      rcases List.mem_cons.mp hg with rfl | he
      · simp only [plug, Frame.put]
        split <;> simp [neg,hn]
      · have hp := ih ⟨g,he,hd,hn⟩
        simp only [plug, Frame.put]
        split <;> simp [neg,hp]
  exact aux _ s.first.1.1 _

theorem fill_kind (h : ℕ) {b : Bool} (s : S b) :
    kind h (fill s.val) = .mixed b := by
  apply (kind_mixed ..).mpr
  refine ⟨fill_neg _, ?_⟩
  have hr := fill_root s
  cases he : fill s.val <;> simp_all [rootIs, sign]

theorem move_transfer (q : request) (hne : q ≠ free) (b : Bool) (m : Move b) (t : S m.next) :
    accepts q (m.frame.put (fill t.val)).X ↔
    let p := markedPlan b m.dir m.next (kind (height q) m.side)
    enabled p q ∧ accepts (child p q (!m.dir)) m.side.X ∧
      accepts (child p q m.dir) t.val.seen := by
  have hr := fill_root t
  have hl := fill_legal t.val
  have hh := fill_kind (height q) t
  have e : (fill t.val).X = t.val.seen := rfl
  obtain ⟨d,x,v,hx,hv⟩ := m
  cases d
  · have he := node_transfer q b (fill t.val) x hne ⟨hl,hx,hv⟩
    rw [hh,e] at he
    exact he.trans (and_congr_right fun _ ↦ and_comm)
  · have ht : (fill t.val).accepts b := by
      change (fill t.val).rootIs v at hr
      have hv' : v ≠ b := hv
      cases eh : fill t.val <;> simp_all [rootIs,Tree.accepts]
    have he := node_transfer q b x (fill t.val) hne ⟨hx,hl,ht⟩
    rw [hh,e] at he
    exact he

theorem V_fullSum (q : request) (hne : q ≠ free) (b : Bool) :
    V b q = (fullSum masses q b).2 := by
  refine (Renewal.restart b (event q)).trans ?_
  rw [← (vstep_sum q hne b).tsum_eq]
  apply tsum_congr
  intro m
  let p := markedPlan b m.dir m.next (kind (height q) m.side)
  by_cases h : enabled p q ∧ accepts (child p q (!m.dir)) m.side.X
  · have e : vstep q b m = m.weight 1 * Renewal.V m.next (event (child p q m.dir)) := by
      have hp := h.1
      have hs := h.2
      unfold p at hp hs
      simp only [vstep,vPart, hp, hs, and_self, if_true]
      exact congrArg (m.weight 1 * ·) (Renewal.restrict_eq m.next (event (child p q m.dir)))
    rw [e, Renewal.V, ← tsum_mul_left]
    apply tsum_congr
    intro t
    have he := move_transfer q hne b m t
    have hi : accepts q (m.frame.put (fill t.val)).X ↔ accepts (child p q m.dir) t.val.seen :=
      he.trans (and_iff_right h.1 |>.trans (and_iff_right h.2))
    simp only [event,Set.mem_ofPred_eq,← show fill t.val = plug t.val.path (node t.val.label nil nil) from rfl,hi]
    by_cases hx : accepts (child p q m.dir) t.val.seen <;> simp [hx]
  · have e : vstep q b m = 0 := by
      unfold p at h
      simp [vstep,vPart,h]
    rw [e]
    refine Eq.trans ?_ (show (∑' _ : S m.next, (0:ℝ)) = 0 from tsum_zero)
    apply tsum_congr
    intro t
    apply if_neg
    intro H
    have hh := (move_transfer q hne b m t).mp H
    exact h ⟨hh.1,hh.2.1⟩
end
end P306.Query
