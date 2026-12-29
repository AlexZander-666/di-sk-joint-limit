import Stable
import Counts
namespace P306
open P306.Tree Finset
noncomputable section
open scoped Classical
abbrev Result := Fin 8 → ℕ
def finiteLaw (n : ℕ) (E : Set Result) : ℝ :=
  (((trees n).filter (fun t ↦ t.X ∈ E)).card : ℝ) / (trees n).card

structure Stop where
  path : List Frame
  label : Bool
  first : firstStop path
  valid : ∀ x : Tree, x.legal → x.rootIs label → (plug path x).legal

namespace Stop
def seen (s : Stop) : Result := (plug s.path (node s.label nil nil)).X
def mass (s : Stop) : ℝ := (3 - 2 * Real.sqrt 2) ^ cost s.path / 2
def fiber (n : ℕ) (s : Stop) : Finset Tree :=
  (roots s.label (n - cost s.path)).image (plug s.path)

theorem seen_eq (s : Stop) (x : Tree) (hx : x.legal) (hr : x.rootIs s.label) :
    (plug s.path x).X = s.seen := by
  apply same_vector _ _ _ s.first.1 (s.valid x hx hr)
  exact s.valid _ (by simp [legal, accepts]) (by simp [rootIs])

theorem fiber_card (s : Stop) (n : ℕ) (hs : 2 * cost s.path < n) :
    ((s.fiber n).card : ℝ) = a (n - cost s.path) := by
  rw [fiber, card_image_of_injOn, card_roots]
  intro x hx y hy e
  have h := (mem_roots.mp hx).1.2
  have g := (mem_roots.mp hy).1.2
  exact (unique_completion _ _ x y s.first s.first (by omega) (by omega) e).2

theorem separate (n : ℕ) (s t : Stop) (hs : 2 * cost s.path < n)
    (ht : 2 * cost t.path < n) (hne : s ≠ t) : Disjoint (s.fiber n) (t.fiber n) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,he⟩ := mem_image.mp hz'
  obtain ⟨⟨_,h⟩,rx⟩ := mem_roots.mp hx
  obtain ⟨⟨_,g⟩,ry⟩ := mem_roots.mp hy
  obtain ⟨eq,rfl⟩ := unique_completion _ _ x y s.first t.first (by omega) (by omega) he.symm
  have el : s.label = t.label := by
    cases x <;> simp [rootIs] at rx ry; grind
  apply hne
  cases s; cases t; simp_all

theorem dominate (n : ℕ) (hn : 0 < n) (E : Set Result) (S : Finset Stop)
    (hS : ∀ s ∈ S, 2 * cost s.path < n ∧ s.seen ∈ E) :
    ∑ s ∈ S, s.mass ≤ finiteLaw n E := by
  have sub : S.biUnion (fiber n) ⊆ (trees n).filter (fun t ↦ t.X ∈ E) := by
    intro u hu
    obtain ⟨s,hs,hsu⟩ := mem_biUnion.mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hsu
    obtain ⟨⟨hl,hc⟩,hr⟩ := mem_roots.mp hx
    obtain ⟨hd,he⟩ := hS s hs
    exact mem_filter.mpr ⟨mem_trees.mpr ⟨s.valid x hl hr, by rw [count_plug]; omega⟩,
      by rwa [seen_eq s x hl hr]⟩
  have h := card_le_card sub
  rw [card_biUnion (fun s hs t ht hn ↦ separate n s t (hS _ hs).1 (hS _ ht).1 hn)] at h
  unfold finiteLaw
  rw [card_trees n hn, le_div_iff₀ (mul_pos (by norm_num) (ha.toRec.pos hn)), sum_mul]
  refine le_trans ?_ (Nat.cast_le.mpr h)
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro s hs
  have hd := (hS s hs).1
  rw [fiber_card s n hd, mass]
  exact le_trans (le_of_eq (by ring)) (ha.toRec.lower (n:=n) (d:=cost s.path) (by omega))

end Stop
end
end P306
