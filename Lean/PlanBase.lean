import Stable
import Shape
namespace P306.Query
open P306.Tree
open scoped Classical
noncomputable section
def sign : Tree → Bool
  | nil => true
  | node b _ _ => b

def kind (h : ℕ) (t : Tree) : Kind :=
  if neg t then .mixed (sign t) else .chain (min t.count h)

def subvector (l r : Tree) (d : Bool) : vector := if d then r.X else l.X

theorem kind_nil (h : ℕ) : kind h nil = .chain 0 := by simp [kind, neg, count]
theorem kind_zero {h : ℕ} (hh : 0 < h) (t : Tree) :
    kind h t = .chain 0 ↔ t = nil := by
  cases t with
  | nil => simp [kind_nil]
  | node b l r =>
    unfold kind
    split <;> simp [count] ; omega

theorem kind_mixed (h : ℕ) (t : Tree) (b : Bool) :
    kind h t = .mixed b ↔ neg t ∧ sign t = b := by
  unfold kind
  split <;> simp_all

theorem kind_root {h : ℕ} (hh : 0 < h) (t : Tree) :
    (kind h t).root = match t with | nil => none | node b _ _ => some b := by
  cases t with
  | nil => simp [kind_nil, Kind.root]
  | node b l r =>
    by_cases hc : neg (node b l r)
    · simp [kind, hc, Kind.root, sign]
    · have hb : b = true := by cases b <;> simp_all [neg]
      have hp : 0 < min (node b l r).count h := by simp only [count]; omega
      unfold kind
      rw [if_neg hc]
      cases he : min (node b l r).count h with
      | zero => omega
      | succ => simp [Kind.root, hb]
end
end P306.Query
