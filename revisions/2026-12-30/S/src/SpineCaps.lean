import SpineSpace
namespace P306.Revision.Spine
open P306.Tree MeasureTheory Filter Topology
open scoped Classical
noncomputable section

def good (i : Sign) (u : Tree) := u.legal ∧ ∀ b, i = some b → u.rootIs b
def tree : ℕ → Sign → Ω → Tree
  | 0,i,_ => node (i.getD true) nil nil
  | k+1,i,w =>
    let s := (hd i w).val
    plug s.path (tree k (some s.label) (tl w))

theorem nonempty_path (s : Stop) : s.path ≠ [] := by
  have h := s.first.1.1
  intro e
  simp [hits,e] at h

theorem good_plug {i : Sign} (s : Block i) {t : Tree} (ht : good (some s.val.label) t) :
    good i (plug s.val.path t) := by
  refine ⟨s.val.valid t ht.1 (ht.2 _ rfl),?_⟩
  intro b hb
  have h := s.property b hb
  rw [← h]
  cases e : s.val.path with
  | nil => exact (nonempty_path s.val e).elim
  | cons f fs => simp only [plug,topLabel,Frame.put]; split <;> rfl

theorem tree_good (k : ℕ) (i : Sign) (w : Ω) : good i (tree k i w) := by
  induction k generalizing i w with
  | zero => cases i <;> simp [tree,good,legal,accepts,rootIs]
  | succ k ih => exact good_plug (hd i w) (ih _ _)

theorem cap_down {t u : Tree} {k : ℕ} (h : cap (k+1) t = cap (k+1) u) :
    cap k t = cap k u := by
  induction k generalizing t u with
  | zero => rfl
  | succ k ih =>
    cases t <;> cases u <;> simp only [cap,node.injEq,reduceCtorEq] at h ⊢
    exact ⟨h.1,ih h.2.1,ih h.2.2⟩

theorem cap_idem (k : ℕ) (t : Tree) : cap k (cap k t) = cap k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => cases t <;> simp [cap,ih]

theorem plug_same (fs : List Frame) {t u : Tree} {k : ℕ} (h : cap k t = cap k u) :
    cap k (plug fs t) = cap k (plug fs u) := by
  induction fs generalizing k with
  | nil => exact h
  | cons f fs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases d : f.dir <;> simp [plug,Frame.put,d,cap,ih (cap_down h)]

theorem one_deeper (s : Stop) {t u : Tree} {k : ℕ} (h : cap k t = cap k u) :
    cap (k+1) (plug s.path t) = cap (k+1) (plug s.path u) := by
  cases e : s.path with
  | nil => exact (nonempty_path s e).elim
  | cons f fs => cases d : f.dir <;> simp [plug,Frame.put,d,cap,plug_same fs h]

def view (k : ℕ) (i : Sign) (w : Ω) := cap k (tree k i w)
theorem consistent (k l : ℕ) (i : Sign) (w : Ω) (h : k ≤ l) :
    cap k (tree l i w) = view k i w := by
  induction k generalizing l i w with
  | zero => rfl
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l => exact one_deeper (hd i w).val (ih l _ (tl w) (by omega))

theorem project (k l : ℕ) (i : Sign) (w : Ω) (h : k ≤ l) :
    cap k (view l i w) = view k i w := by
  rw [← consistent k l i w h]
  have H (t : Tree) : cap k (cap l t) = cap k t := by
    have aux : ∀ j, j ≤ l → cap j (cap l t) = cap j t := by
      intro j hj
      induction hj using Nat.decreasingInduction with
      | self => exact cap_idem _ _
      | of_succ j _ ih => exact cap_down ih
    exact aux k h
  exact H _

def record (w : Ω) : Stop := (hd none w).val
theorem compatibility (k : ℕ) (w : Ω) (h : cost (record w).path < k) :
    ∃ t : Tree, t.legal ∧ t.rootIs (record w).label ∧
      cap k (plug (record w).path t) = view k none w := by
  cases k with
  | zero => omega
  | succ k =>
    have g := tree_good k (some (record w).label) (tl w)
    exact ⟨_,g.1,g.2 _ rfl,rfl⟩

def pull (k : ℕ) (s : Stop) (A : Set Tree) : Set Tree :=
  {t | cap (k+1) (plug s.path t) ∈ A}
theorem event_rec (k : ℕ) (i : Sign) (A : Set Tree) :
    view (k+1) i ⁻¹' A =
      branch i (fun s => view k (some s.val.label) ⁻¹' pull k s.val A) := by
  ext w
  let s := (hd i w).val
  let t := tree k (some s.label) (tl w)
  change cap (k+1) (plug s.path t) ∈ A ↔ cap (k+1) (plug s.path (cap k t)) ∈ A
  rw [one_deeper s (cap_idem k t)]

theorem view_meas (k : ℕ) (i : Sign) (A : Set Tree) :
    MeasurableSet (view k i ⁻¹' A) := by
  induction k generalizing i A with
  | zero =>
    let _ : MeasurableSpace Tree := ⊤
    exact (measurable_const (a:=nil) : Measurable (fun _ : Ω => nil)) (show MeasurableSet A from trivial)
  | succ k ih =>
    rw [event_rec]
    exact branch_meas _ fun _ => ih _ _

theorem record_law (P : Stop → Prop) :
    μ.real {w | P (record w)} = ∑' s, Stop.restrict P s := by
  let E := {s : Block none | P s.val}
  have hE : MeasurableSet E := Set.to_countable E |>.measurableSet
  change μ.real (hd none ⁻¹' E) = _
  rw [Measure.real,← Measure.map_apply (hd_meas none) hE, hd_map,
      PMF.toMeasure_apply _ hE, ENNReal.tsum_toReal_eq]
  · let e : Block none ≃ Stop := ⟨Subtype.val,fun s => ⟨s,by simp [fits]⟩,fun _ => rfl,fun _ => rfl⟩
    rw [← e.tsum_eq (Stop.restrict P)]
    apply tsum_congr
    intro s
    by_cases hp : P s.val
    · rw [Set.indicator_of_mem (show s ∈ E from hp)]
      change (ENNReal.ofReal (weight s)).toReal = Stop.restrict P s.val
      rw [ENNReal.toReal_ofReal (weight_nn _)]
      simp [Stop.restrict,hp,weight,scale]
    · simp [E,Set.indicator,Stop.restrict,hp,e]
  · intro s
    unfold Set.indicator
    split
    · exact ENNReal.ofReal_ne_top
    · simp

end
end P306.Revision.Spine
