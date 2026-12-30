import Cutoff
import RestartLaw

namespace P306.Revision
open P306.Tree P306.Query
open scoped Classical
noncomputable section

def x : Result := fun j => if j.val < 2 ∨ 6 ≤ j.val then 1 else 0
def minusLeaf := node false nil nil
def plusLeaf := node true nil nil
def m₁ : Move true :=
  ⟨false,minusLeaf,false,by simp [minusLeaf,legal,Tree.accepts],by simp [minusLeaf,Tree.accepts]⟩
def m₂ : Move false :=
  ⟨true,minusLeaf,true,by simp [minusLeaf,legal,Tree.accepts],by simp⟩
def m₃ : Move true := m₁

theorem two_steps (f g : Frame) (h : doneAt [f,g]) : firstStop [f,g] := by
  refine ⟨h, ?_⟩
  intro a b e ha
  have hl : 2 = a.length + b.length := by simpa using congrArg List.length e
  have hm : 2 ≤ a.length := by
    cases a with
    | nil => simp [doneAt,hits] at ha
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [doneAt, hits, List.mem_singleton, exists_eq_left] at ha
        cases y.dir <;> grind
      | cons => simp
  exact List.length_eq_zero_iff.mp (by omega)

def figure : Stop where
  path := [m₁.frame,m₂.frame]
  label := true
  first := two_steps _ _ (by
    simp [m₁,m₂,Move.frame,doneAt,hits,minusLeaf,neg])
  valid := by
    intro t ht hr
    cases t with
    | nil => contradiction
    | node =>
      simp only [rootIs] at hr
      simp [plug,Frame.put,m₁,m₂,Move.frame,legal,Tree.accepts,minusLeaf,hr] at ht ⊢
      tauto

def freshStop : S false := ⟨{
  path := [m₂.frame,m₃.frame]
  label := false
  first := two_steps _ _ (by
    simp [m₁,m₂,m₃,Move.frame,doneAt,hits,minusLeaf,neg])
  valid := by
    intro t ht _
    simp [plug,Frame.put,m₁,m₂,m₃,Move.frame,legal,Tree.accepts,minusLeaf,ht]
  }, rfl⟩

theorem figure_value : figure.seen = x := by funext i; fin_cases i <;> rfl

theorem figure_full (t : Tree) (hl : t.legal) (hr : t.rootIs true) :
    (plug figure.path t).X = x := (figure.seen_eq t hl hr).trans figure_value

theorem figure_cost :
    cost figure.path = 4 ∧ figure.mass = (3 - 2 * Real.sqrt 2)^4 / 2 ∧
    2 * cost figure.path < 9 ∧ ¬ 2 * cost figure.path < 8 :=
  ⟨rfl,rfl,by decide,by decide⟩

theorem figure_sizes (t : Tree) :
    (plug figure.path t).count = 9 → (m₂.frame.put t).count = 7 ∧ t.count = 5 := by
  rw [count_plug, figure_cost.1]
  simp only [m₂, Move.frame, Frame.put, ↓reduceIte, minusLeaf, count]
  omega

theorem figure_boundary (t : Tree) :
    (plug figure.path t).count = 8 → (m₂.frame.put t).count = 6 ∧ t.count = 4 := by
  rw [count_plug, figure_cost.1]
  simp only [m₂, Move.frame, Frame.put, ↓reduceIte, minusLeaf, count]
  omega

theorem suffix_test :
    hits false [m₂.frame] ∧ ¬ hits true [m₂.frame] ∧ ¬ firstStop [m₂.frame] ∧
    Renewal.covers (⟨figure,rfl⟩ : S true) ⟨m₁,freshStop⟩ ∧
    (m₂.frame.put plusLeaf).X 3 = 1 ∧ (fill freshStop.val).X 3 = 0 ∧
    Renewal.seen (⟨m₁,freshStop⟩ : Renewal.Joint true) = x := by
  have hc : Renewal.covers (⟨figure,rfl⟩ : S true) ⟨m₁,freshStop⟩ :=
    ⟨[m₃.frame],rfl,rfl⟩
  refine ⟨?_,?_,?_,hc,rfl,rfl,(Renewal.seen_of_covers hc).trans figure_value⟩ <;>
    simp [firstStop,doneAt,hits,m₂,minusLeaf,Move.frame,neg]

theorem impossible (y : Result) (hy : y 7 ≠ y 1) : Stop.law {y} = 0 := by
  unfold Stop.law
  rw [← tsum_zero (α := ℝ) (β := Stop)]
  apply tsum_congr
  intro s
  apply if_neg
  intro h
  have he : (fill s).X = y := h
  apply hy
  rw [← he]
  exact (breadth_recovery _ (fill_legal s)).2.2

theorem last_zero : Stop.law {Function.update x 7 0} = 0 :=
  impossible _ (by decide)

def checkPair : request := fun j => if j.val = 2 ∨ j.val = 4 then some 3 else none
def checkRight : request := fun j =>
  if j.val = 2 then some 0 else if j.val = 4 then some 1 else none
def positiveTwo := node true plusLeaf nil
def rightExample := node false nil plusLeaf

theorem send_pair :
    height checkPair = 4 ∧
    kind 4 positiveTwo = .chain 2 ∧ kind 4 rightExample = .mixed false ∧
    (let p := planOf true (.chain 2) (.mixed false)
     enabled p checkPair ∧ child p checkPair false = free ∧ child p checkPair true = checkRight) ∧
    (node true positiveTwo rightExample).legal ∧
    Query.accepts checkRight rightExample.X ∧
    Query.accepts checkPair (node true positiveTwo rightExample).X := by
  refine ⟨by decide +kernel,?_,?_,by decide +kernel,?_,by decide +kernel,by decide +kernel⟩ <;>
    simp [positiveTwo,rightExample,plusLeaf,kind,neg,sign,count,legal,Tree.accepts]

end
end P306.Revision
