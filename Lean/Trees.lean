import Std

/-! Signed ordered trees. A true label is positive. -/
namespace P306
inductive Tree where
  | nil
  | node (sign : Bool) (left right : Tree)
  deriving DecidableEq, Repr

namespace Tree
def count : Tree → Nat
  | nil => 0
  | node _ l r => 1 + l.count + r.count

def accepts (b : Bool) : Tree → Prop
  | nil => True
  | node s _ _ => s ≠ b

def legal : Tree → Prop
  | nil => True
  | node b l r => l.legal ∧ r.legal ∧ r.accepts b

def pre (rev : Bool) : Tree → List Bool
  | nil => []
  | node b l r =>
    if rev then b :: (r.pre rev ++ l.pre rev) else b :: (l.pre rev ++ r.pre rev)

def ino (rev : Bool) : Tree → List Bool
  | nil => []
  | node b l r =>
    if rev then r.ino rev ++ b :: l.ino rev else l.ino rev ++ b :: r.ino rev

def post (rev : Bool) : Tree → List Bool
  | nil => []
  | node b l r =>
    if rev then r.post rev ++ l.post rev ++ [b] else l.post rev ++ r.post rev ++ [b]

def joinRows : List (List Bool) → List (List Bool) → List (List Bool)
  | [], v => v
  | u :: us, [] => u :: us
  | u :: us, v :: vs => (u ++ v) :: joinRows us vs

def levels (rev : Bool) : Tree → List (List Bool)
  | nil => []
  | node b l r =>
    [b] :: if rev then joinRows (r.levels rev) (l.levels rev)
      else joinRows (l.levels rev) (r.levels rev)

def run : List Bool → Nat
  | [] => 0
  | false :: _ => 0
  | true :: xs => run xs + 1

def p (t : Tree) := run (t.pre false)
def q (t : Tree) := run (t.pre true)
def bfs (rev : Bool) (t : Tree) := run (t.levels rev).flatten

def X (t : Tree) (i : Fin 8) : Nat :=
  match i.val with
  | 0 => t.p
  | 1 => t.q
  | 2 => run (t.ino false)
  | 3 => run (t.ino true)
  | 4 => run (t.post false)
  | 5 => run (t.post true)
  | 6 => t.bfs false
  | _ => t.bfs true

theorem run_stop (xs ys : List Bool) : run (xs ++ false :: ys) = run xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [run, ih]

@[simp] theorem rows_nil (u : List (List Bool)) : joinRows u [] = u := by
  cases u <;> rfl

theorem p_pos_node (l r : Tree) (h : r.accepts true) :
    (node true l r).p = l.p + 1 := by
  cases r with
  | nil => simp [p, pre, run]
  | node b a c =>
    cases b
    · simp [p, pre, run, run_stop]
    · simp [accepts] at h

theorem breadth_recovery (t : Tree) (h : t.legal) :
    t.q ≤ t.p ∧ t.bfs false = min t.p (t.q + 1) ∧ t.bfs true = t.q := by
  induction t with
  | nil => decide
  | node b l r ih _ =>
    obtain ⟨hl, _, hr⟩ := h
    cases b
    · simp [q, p, pre, bfs, levels, run]
    rw [p_pos_node l r hr]
    cases r with
    | nil =>
      have hq : (node true l nil).q = l.q + 1 := by simp [q, pre, run]
      have hb (d : Bool) : (node true l nil).bfs d = l.bfs d + 1 := by
        cases d <;> simp [bfs, levels, run, joinRows]
      rw [hq, hb, hb]
      obtain ⟨a,b,c⟩ := ih hl
      omega
    | node s u v =>
      cases s
      · cases l with
        | nil => simp [bfs, q, p, pre, levels, joinRows, run]
        | node f a c =>
          cases f <;> simp [bfs, q, p, pre, levels, joinRows, run] <;> omega
      · simp [accepts] at hr

end Tree
end P306
