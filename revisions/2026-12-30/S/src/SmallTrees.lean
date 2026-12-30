import Calculations

namespace P306.Revision
open P306.Tree Finset
open scoped Classical
noncomputable section

theorem opening :
    (node true minusLeaf nil).legal ∧ (node true nil minusLeaf).legal ∧
    (node true minusLeaf nil).pre false = [true,false] ∧
    (node true nil minusLeaf).pre false = [true,false] ∧
    (node true minusLeaf nil).ino false = [false,true] ∧
    (node true nil minusLeaf).ino false = [true,false] := by
  simp [minusLeaf,legal,accepts,pre,ino]

theorem size_two :
    (Tail.block 1 0).card = 4 ∧ (Tail.block 0 1).card = 2 ∧
    ((Tail.block 1 0).card : ℝ) / (trees 2).card = 2/3 := by
  have h₁ : a 1 = 1 := by simpa using a_step 0
  have h₂ : a 2 = 3 := by simpa [sum_range_succ,h₁] using a_step 1
  have hl : ((Tail.block 1 0).card : ℝ) = 4 := by
    rw [Tail.card_block, Nat.cast_mul, Nat.cast_mul, card_trees_all, card_rights]
    norm_num [h₁]
  have hr : ((Tail.block 0 1).card : ℝ) = 2 := by
    rw [Tail.card_block, Nat.cast_mul, Nat.cast_mul, card_trees_all, card_rights]
    norm_num [h₁]
  refine ⟨by exact_mod_cast hl,by exact_mod_cast hr,?_⟩
  rw [hl,card_trees 2 (by decide),h₂]
  norm_num

theorem flip_ino (t : Tree) : t.flipSign.ino false = (t.ino false).map (!·) := by
  induction t <;> simp_all [flipSign,ino]

theorem flip_event (t : Tree) (ht : 0 < t.count) :
    t.flipSign.X ∈ Query.event I₀ ↔ t.X ∉ Query.event I₀ := by
  have event (z : Tree) : z.X ∈ Query.event I₀ ↔ run (z.ino false) = 0 := by
    constructor
    · intro h
      have e := h (2 : Fin 8)
      change some 0 = (none : Option ℕ) ∨ some 0 = some (run (z.ino false)) at e
      simpa [eq_comm] using e
    · intro h i
      by_cases hi : i.val = 2
      · have hi' : i = 2 := Fin.ext hi
        subst i
        exact Or.inr (congrArg some h.symm)
      · exact Or.inl (by simp [I₀,hi])
  rw [event,event,flip_ino]
  rw [← Tail.length_ino t false] at ht
  cases he : t.ino false with
  | nil => rw [he] at ht; contradiction
  | cons a l => cases a <;> simp [run]

theorem finite_iop (n : ℕ) (hn : 0 < n) : finiteLaw n (Query.event I₀) = 1/2 := by
  let E := Query.event I₀
  let D := Eᶜ
  have hf : ((trees n).filter (fun t => t.X ∈ E)).image flipSign =
      (trees n).filter (fun t => t.X ∈ D) := by
    ext t
    rw [mem_image,mem_filter]; change _ ↔ t ∈ trees n ∧ t.X ∉ E
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      have h := mem_trees.mp hu
      exact ⟨by simpa using hu,fun hw => (flip_event u (by omega)).mp hw he⟩
    · rintro ⟨ht,he⟩
      have h := mem_trees.mp ht
      exact ⟨t.flipSign, mem_filter.mpr ⟨by simpa using ht,
        (flip_event t (by omega)).mpr he⟩, flip_twice _⟩
  have eq : finiteLaw n D = finiteLaw n E := by
    have hc := congrArg Finset.card hf
    rw [card_image_of_injective _ flip_twice.injective] at hc
    unfold finiteLaw
    congr 2
    convert hc.symm using 3
  change finiteLaw n E = _
  linarith only [eq,finite_compl hn E]

def omi : Tree → ℕ
  | nil => 0
  | node b l r => (if b then 0 else 1) + omi l + omi r

def pairCount (i j : ℕ) := (trees 3).filter
  (fun t => omi t = 1 ∧ t.X 3 = i ∧ t.X 4 = j)

theorem leaf_shape (t : Tree) (h : t.count = 1) : ∃ c, t = node c nil nil := by
  have e (u : Tree) (hu : u.count = 0) : u = nil := by
    cases u with
    | nil => rfl
    | node => simp only [count] at hu; omega
  cases t with
  | nil => contradiction
  | node c l r =>
    simp only [count] at h
    exact ⟨c,by rw [e l (by omega), e r (by omega)]⟩

theorem shape_two (t : Tree) (h : t.count = 2) : ∃ b c,
    t = node b (node c nil nil) nil ∨ t = node b nil (node c nil nil) := by
  cases t with
  | nil => contradiction
  | node b l r =>
    simp only [count] at h
    rcases show l.count = 1 ∧ r.count = 0 ∨ l.count = 0 ∧ r.count = 1 by omega with h'|h'
    · obtain ⟨c,rfl⟩ := leaf_shape _ h'.1
      have er : r = nil := mem_singleton.mp (show r ∈ ({nil} : Finset Tree) by
        cases r <;> simp_all [count])
      exact ⟨b,c,Or.inl (by rw [er])⟩
    · obtain ⟨c,rfl⟩ := leaf_shape _ h'.2
      have el : l = nil := by cases l <;> simp_all [count]
      exact ⟨b,c,Or.inr (by rw [el])⟩

/-- The only shapes come from the three splits of the two non-root vertices.
The Boolean tests below are exact implications for the signs on each shape. -/
theorem three_vertices : (pairCount 0 1).card = 2 ∧ (pairCount 1 0).card = 1 := by
  let u := node true nil (node false plusLeaf nil)
  let v := node true plusLeaf minusLeaf
  let w := node true (node true nil minusLeaf) nil
  have both (t : Tree) (h : t.count = 3) :
      (t ∈ pairCount 0 1 ↔ t = u ∨ t = v) ∧ (t ∈ pairCount 1 0 ↔ t = w) := by
    simp only [pairCount,mem_filter,mem_trees,h,and_true]
    cases t with
    | nil => contradiction
    | node b l r =>
      simp only [count] at h
      have zero (a : Tree) (ha : a.count = 0) : a = nil := by
        cases a <;> simp_all [count]
      rcases show l.count = 0 ∨ l.count = 1 ∨ r.count = 0 by omega with hl|hl|hr
      · obtain ⟨c,d,hc|hc⟩ := shape_two r (by omega) <;> rw [zero l hl,hc]
        all_goals simp [u,v,w,plusLeaf,minusLeaf,legal,accepts,omi,X,ino,post]
        all_goals grind [run]
      · obtain ⟨c,hc⟩ := leaf_shape l hl
        obtain ⟨d,hd⟩ := leaf_shape r (by omega)
        rw [hc,hd]
        simp [u,v,w,plusLeaf,minusLeaf,legal,accepts,omi,X,ino,post]; grind [run]
      · obtain ⟨c,d,hc|hc⟩ := shape_two l (by omega) <;> rw [zero r hr,hc]
        all_goals simp [u,v,w,plusLeaf,minusLeaf,legal,accepts,omi,X,ino,post]
        all_goals grind [run]
  have h₁ : pairCount 0 1 = {u,v} := by
    ext t
    rw [mem_insert,mem_singleton]
    by_cases ht : t.count = 3
    · exact (both t ht).1
    · have hu : t ≠ u := fun e => ht (e ▸ rfl)
      have hv : t ≠ v := fun e => ht (e ▸ rfl)
      simp [pairCount, ht, hu, hv]
  have h₂ : pairCount 1 0 = {w} := by
    ext t
    rw [mem_singleton]
    by_cases ht : t.count = 3
    · exact (both t ht).2
    · have hw : t ≠ w := fun e => ht (e ▸ rfl)
      simp [pairCount, ht, hw]
  rw [h₁,h₂]
  simp [u,v,plusLeaf]

end
end P306.Revision
