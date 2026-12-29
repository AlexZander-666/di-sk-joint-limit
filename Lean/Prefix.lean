import Trees
namespace P306
open Tree
structure Frame where
  sign : Bool
  dir : Bool
  side : Tree
  deriving DecidableEq

def Frame.put (f : Frame) (x : Tree) :=
  if f.dir then node f.sign f.side x else node f.sign x f.side

def plug : List Frame → Tree → Tree
  | [], x => x
  | f :: fs, x => f.put (plug fs x)

def cost : List Frame → Nat
  | [] => 0
  | f :: fs => 1 + f.side.count + cost fs

theorem count_plug (fs : List Frame) (x : Tree) :
    (plug fs x).count = cost fs + x.count := by
  induction fs with
  | nil => simp [plug, cost]
  | cons f fs ih =>
    simp only [plug, Frame.put, cost]
    split <;> simp only [count, ih] <;> omega

def neg : Tree → Prop
  | nil => False
  | node b l r => b = false ∨ neg l ∨ neg r

def hits (d : Bool) (fs : List Frame) : Prop :=
  ∃ f ∈ fs, f.dir ≠ d ∧ neg f.side

def doneAt (fs : List Frame) : Prop := hits false fs ∧ hits true fs

def firstStop (fs : List Frame) : Prop :=
  doneAt fs ∧ ∀ a b, fs = a ++ b → doneAt a → b = []

theorem plug_unique_aux (fs gs : List Frame) (x y : Tree)
    (hx : cost fs < x.count) (hy : cost gs < y.count)
    (eq : plug fs x = plug gs y) :
    (∃ bs, gs = fs ++ bs ∧ x = plug bs y) ∨ (∃ bs, fs = gs ++ bs ∧ y = plug bs x) := by
  induction fs generalizing gs with
  | nil => exact .inl ⟨gs, rfl, eq⟩
  | cons f fs ih =>
    cases gs with
    | nil => exact .inr ⟨_, rfl, eq.symm⟩
    | cons g gs =>
      obtain ⟨b,d,t⟩ := f
      obtain ⟨c,e,u⟩ := g
      simp only [cost] at hx hy
      have H : t.count < (plug fs x).count := by rw [count_plug]; omega
      have K : u.count < (plug gs y).count := by rw [count_plug]; omega
      have ds : d = e := by
        cases d <;> cases e <;> try rfl
        all_goals
          simp [plug, Frame.put] at eq
          grind
      subst e
      have z : b = c ∧ t = u ∧ plug fs x = plug gs y := by
        cases d <;> simp [plug, Frame.put] at eq <;> grind
      obtain ⟨rfl,rfl,h⟩ := z
      rcases ih gs (by omega) (by omega) h with ⟨bs,rfl,w⟩ | ⟨bs,rfl,w⟩
      · exact .inl ⟨bs,rfl,w⟩
      · exact .inr ⟨bs,rfl,w⟩

theorem unique_completion (fs gs : List Frame) (x y : Tree)
    (hf : firstStop fs) (hg : firstStop gs)
    (hx : cost fs < x.count) (hy : cost gs < y.count)
    (eq : plug fs x = plug gs y) : fs = gs ∧ x = y := by
  rcases plug_unique_aux fs gs x y hx hy eq with ⟨bs,h,w⟩ | ⟨bs,h,w⟩
  · have := hg.2 fs bs h hf.1
    subst bs
    exact ⟨by simpa using h.symm, w⟩
  · have := hf.2 gs bs h hg.1
    subst bs
    exact ⟨by simpa using h, w.symm⟩
end P306
