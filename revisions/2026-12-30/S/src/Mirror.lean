import SmallTrees
namespace P306.Revision.Finite
open P306.Tree
noncomputable section

/-- Concatenation along the chain of right children. -/
def catR : Tree → Tree → Tree
  | nil,t => t
  | node b l r,t => node b l (catR r t)
def mirror : Tree → Tree
  | nil => nil
  | node b l r => catR (mirror r) (node b (mirror l) nil)

@[simp] theorem catR_nil (t : Tree) : catR t nil = t := by
  induction t <;> simp_all [catR]
theorem catR_assoc (t u v : Tree) : catR (catR t u) v = catR t (catR u v) := by
  induction t <;> simp_all [catR]
theorem mirror_cat (t u : Tree) : mirror (catR t u) = catR (mirror u) (mirror t) := by
  induction t <;> simp_all [catR,mirror,catR_assoc]
@[simp] theorem mirror_sq (t : Tree) : mirror (mirror t) = t := by
  induction t with
  | nil => rfl
  | node b l r il ir => rw [mirror,mirror_cat,mirror,il,ir]; rfl

theorem mirror_tail (t u : Tree) (ht : t.legal) (hu : u.legal)
    (h : ∀ b, u.rootIs b → t.accepts b) : (catR (mirror t) u).legal := by
  induction t generalizing u with
  | nil => exact hu
  | node b l r il ir =>
    obtain ⟨hl,hr,ha⟩ := ht
    rw [mirror,catR_assoc,catR]
    apply ir _ hr
    · have H : (mirror l).legal := by
        simpa using il nil hl (by simp [legal]) (by simp [rootIs])
      refine ⟨H,hu,?_⟩
      cases u with
      | nil => trivial
      | node c x y => exact Ne.symm (h c rfl)
    · intro c hc
      change b = c at hc
      exact hc ▸ ha

theorem mirror_legal (t : Tree) (h : t.legal) : (mirror t).legal := by
  simpa using mirror_tail t nil h (by simp [legal]) (by simp [rootIs])

theorem catR_counts (t u : Tree) :
    (catR t u).count = t.count + u.count ∧ omi (catR t u) = omi t + omi u := by
  induction t <;> simp_all [count,omi,catR,Nat.add_assoc]

theorem mirror_counts (t : Tree) :
    (mirror t).count = t.count ∧ omi (mirror t) = omi t := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | node b l r il ir =>
    rw [mirror,(catR_counts _ _).1,(catR_counts _ _).2]
    simp only [count,omi]
    omega

theorem catR_words (t u : Tree) :
    (catR t u).pre false = t.pre false ++ u.pre false ∧
    (catR t u).ino false = t.ino false ++ u.ino false := by
  induction t <;> simp_all [catR,pre,ino]

theorem mirror_words (t : Tree) :
    (mirror t).pre false = t.ino true ∧ (mirror t).ino false = t.post true := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | node b l r il ir =>
    rw [mirror,(catR_words _ _).1,(catR_words _ _).2]
    simp [pre,ino,post,il,ir]

theorem mirror_values (t : Tree) :
    (mirror t).X 0 = t.X 3 ∧ (mirror t).X 2 = t.X 5 ∧
    (mirror t).X 3 = t.X 0 ∧ (mirror t).X 5 = t.X 2 := by
  have h := mirror_words (mirror t)
  rw [mirror_sq] at h
  exact ⟨congrArg run (mirror_words t).1,congrArg run (mirror_words t).2,
    congrArg run h.1.symm,congrArg run h.2.symm⟩

end
end P306.Revision.Finite
