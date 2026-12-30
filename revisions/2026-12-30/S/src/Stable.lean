import Prefix
namespace P306
open Tree
inductive Order where | first | middle | last

def word (d : Bool) (o : Order) (t : Tree) :=
  match o with
  | .first => t.pre d
  | .middle => t.ino d
  | .last => t.post d

theorem word_neg (d : Bool) (o : Order) (t : Tree) :
    false ∈ word d o t ↔ neg t := by
  induction t with
  | nil => cases o <;> simp [word, pre, ino, post, neg]
  | node b l r ih jh =>
    cases o <;> cases d <;>
      simp [word, pre, ino, post, neg] at ih jh ⊢ <;> grind

def fixed (u v : List Bool) := ∀ a b, run (u ++ a) = run (v ++ b)

theorem fixed_suffix {u v : List Bool} (h : fixed u v) (a b : List Bool) :
    fixed (u ++ a) (v ++ b) := by
  intro c d
  simp only [List.append_assoc]
  exact h _ _

theorem fixed_prefix {u v : List Bool} (h : fixed u v) (a : List Bool) :
    fixed (a ++ u) (a ++ v) := by
  induction a with
  | nil => exact h
  | cons t a ih =>
    intro c d
    cases t
    · rfl
    · exact congrArg Nat.succ (ih c d)

theorem fixed_neg {u : List Bool} (h : false ∈ u) : fixed u u := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  intro c d
  simp [run_stop]

theorem word_put (d : Bool) (o : Order) (f : Frame) (x y : Tree)
    (h : f.dir ≠ d ∧ neg f.side ∨ fixed (word d o x) (word d o y)) :
    fixed (word d o (f.put x)) (word d o (f.put y)) := by
  have front (a b : List Bool) (g : fixed a b) (s : Bool) :
      fixed (s :: a) (s :: b) := fixed_prefix g [s]
  rcases h with ⟨hd,hn⟩ | h
  · have w := fixed_neg ((word_neg d o f.side).mpr hn)
    obtain ⟨b,e,t⟩ := f
    cases d <;> cases e <;> cases o <;>
      simp [Frame.put, word, pre, ino, post] at hd w ⊢
    all_goals first | exact front _ _ (fixed_suffix w _ _) _ | exact fixed_suffix w _ _
  · obtain ⟨b,e,t⟩ := f
    cases d <;> cases e <;> cases o <;>
      simp [Frame.put, word, pre, ino, post] at h ⊢
    all_goals first
      | exact front _ _ (fixed_suffix h _ _) _
      | exact front _ _ (fixed_prefix h _) _
      | exact fixed_suffix h _ _
      | exact fixed_prefix (front _ _ h _) _
      | exact fixed_prefix (fixed_suffix h _ _) _

theorem fixed_plug (d : Bool) (o : Order) (fs : List Frame) (x y : Tree)
    (h : hits d fs) : fixed (word d o (plug fs x)) (word d o (plug fs y)) := by
  induction fs with
  | nil => simp [hits] at h
  | cons f fs ih =>
    apply word_put
    obtain ⟨g,hg,hg'⟩ := h
    rcases List.mem_cons.mp hg with rfl | he
    · exact Or.inl hg'
    · exact Or.inr (ih ⟨g,he,hg'⟩)

theorem same_vector (fs : List Frame) (x y : Tree) (h : doneAt fs)
    (hx : (plug fs x).legal) (hy : (plug fs y).legal) :
    (plug fs x).X = (plug fs y).X := by
  have equal (d : Bool) (o : Order) :
      run (word d o (plug fs x)) = run (word d o (plug fs y)) := by
    have hd : hits d fs := by cases d; exact h.1; exact h.2
    simpa using fixed_plug d o fs x y hd [] []
  have hp : (plug fs x).p = (plug fs y).p := equal false .first
  have hq : (plug fs x).q = (plug fs y).q := equal true .first
  obtain ⟨_,lf,rf⟩ := breadth_recovery _ hx
  obtain ⟨_,lg,rg⟩ := breadth_recovery _ hy
  funext i
  unfold X
  split
  · exact hp
  · exact hq
  · exact equal false .middle
  · exact equal true .middle
  · exact equal false .last
  · exact equal true .last
  · rw [lf,lg,hp,hq]
  · rw [rf,rg,hq]

end P306
