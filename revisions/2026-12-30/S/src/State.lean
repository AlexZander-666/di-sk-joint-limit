import Limit
import Move
namespace P306
open P306.Tree Finset
noncomputable section
open scoped Classical

def topLabel (fs : List Frame) (b : Bool) := match fs with
  | [] => b
  | f :: _ => f.sign

structure State where
  path : List Frame
  label : Bool
  valid : ∀ x : Tree, x.legal → x.rootIs label → (plug path x).legal
  early : ∀ a b, path = a ++ b → doneAt a → b = []

theorem plug_append (a b : List Frame) (t : Tree) :
    plug (a ++ b) t = plug a (plug b t) := by
  induction a <;> simp_all [plug]

theorem cost_append (a b : List Frame) :
    cost (a ++ b) = cost a + cost b := by
  induction a <;> simp_all [cost, Nat.add_assoc]

namespace State
def start (b : Bool) : State :=
  ⟨[], b, fun _ h _ ↦ h, by intros; simp_all⟩

def push (p : State) (h : ¬ doneAt p.path) (m : Move p.label) : State where
  path := p.path ++ [m.frame]
  label := m.next
  valid := by
    intro x hx hr
    rw [plug_append]
    apply p.valid
    · have r := m.rule
      have a := m.ok
      cases x with
      | nil => contradiction
      | node b l t =>
        simp only [rootIs] at hr
        subst b
        simp only [plug, Frame.put, Move.frame]
        by_cases d : m.dir = true <;> simp_all [legal, accepts]
    · simp only [plug, Frame.put, Move.frame]
      by_cases d : m.dir = true <;> simp [rootIs, d]
  early := by
    intro a b e hd
    by_contra ne
    obtain ⟨c,y,rfl⟩ : ∃ c y, b = c ++ [y] := by
      refine ⟨b.dropLast, b.getLast ne, ?_⟩
      exact (List.dropLast_append_getLast ne).symm
    rw [← List.append_assoc] at e
    have E := List.append_inj_left e (by simp; have := congrArg List.length e; simp at this; omega)
    have := p.early a c E hd
    subst c
    simp at E
    exact h (E.symm ▸ hd)

def acceptsStop (p : State) (s : Stop) :=
  ∃ xs, s.path = p.path ++ xs ∧ topLabel xs s.label = p.label

theorem parent (p : State) (h : ¬ doneAt p.path) (m : Move p.label) (s : Stop)
    (he : (p.push h m).acceptsStop s) : p.acceptsStop s := by
  obtain ⟨xs,hx,_⟩ := he
  exact ⟨m.frame :: xs, by simpa [push] using hx, rfl⟩

theorem unique (p : State) (h : ¬ doneAt p.path) (s : Stop) (m k : Move p.label)
    (hm : (p.push h m).acceptsStop s) (hk : (p.push h k).acceptsStop s) : m = k := by
  obtain ⟨xs,hx,ex⟩ := hm
  obtain ⟨ys,hy,ey⟩ := hk
  have eq := hx.symm.trans hy
  simp [push, Move.frame] at eq ex ey
  cases m; cases k; simp_all
end State
end
end P306
