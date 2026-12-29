import Route
import Mathlib.Tactic.FinCases

namespace P306.Query

inductive Kind where
  | chain (n : ℕ)
  | mixed (b : Bool)
  deriving DecidableEq, Repr

def Kind.root : Kind → Option Bool
  | .chain 0 => none
  | .chain (_+1) => some true
  | .mixed b => some b

def Projection.shift (k : ℕ) : Projection → Projection
  | .base n => .base (k + n)
  | .ask d n => .ask d (k + n)

def Kind.prepend (d : Bool) (z : Projection) : Kind → Projection
  | .chain n => z.shift n
  | .mixed _ => .ask d 0

def rootStep (s : Bool) (z : Projection) : Projection :=
  if s then z.shift 1 else .base 0

/-- Child summary rule of §§2,8.2, using the same pair at all eight coordinates. -/
def planOf (s : Bool) (l r : Kind) : plan := fun i ↦
  match i.val with
  | 0 => rootStep s (l.prepend false (r.prepend true (.base 0)))
  | 1 => rootStep s (r.prepend true (l.prepend false (.base 0)))
  | 2 => l.prepend false (rootStep s (r.prepend true (.base 0)))
  | 3 => r.prepend true (rootStep s (l.prepend false (.base 0)))
  | 4 => l.prepend false (r.prepend true (rootStep s (.base 0)))
  | 5 => r.prepend true (l.prepend false (rootStep s (.base 0)))
  | k => if s then
           if r = .chain 0 then (l.prepend false (.base 0)).shift 1
           else .base (if k = 6 ∧ l.root = some true then 2 else 1)
         else .base 0

/-- Candidate is a continuation on side d; u describes its sibling. -/
def markedPlan (s d t : Bool) (u : Kind) : plan :=
  if d then planOf s u (.mixed t) else planOf s (.mixed t) u

theorem shift_zero_ask (k : ℕ) (z : Projection) (d : Bool) :
    z.shift k = .ask d 0 ↔ k = 0 ∧ z = .ask d 0 := by
  cases z <;> simp [Projection.shift, and_left_comm, and_comm]

theorem root_ne (s : Bool) (z : Projection) (d : Bool) : rootStep s z ≠ .ask d 0 := by
  cases s <;> simp [rootStep, shift_zero_ask]

theorem from_left (z : Projection) (u : Kind) :
    u.prepend false z = .ask true 0 ↔ u = .chain 0 ∧ z = .ask true 0 := by
  cases u <;> simp [Kind.prepend, shift_zero_ask]

theorem from_right (z : Projection) (u : Kind) :
    u.prepend true z = .ask false 0 ↔ u = .chain 0 ∧ z = .ask false 0 := by
  cases u <;> simp [Kind.prepend, shift_zero_ask]

/-- A postorder may skip an empty earlier sibling. Preorders and levels never pass unchanged. -/
def allowed (d empty : Bool) (i : Fin 8) : Prop :=
  i.val = (if d then 3 else 2) ∨ i.val = (if d then 5 else 4) ∨
    (empty = true ∧ i.val = (if d then 4 else 5))

instance (d e : Bool) (i : Fin 8) : Decidable (allowed d e i) := by
  unfold allowed
  infer_instance

def gate (q : request) (d e : Bool) : Prop := ∀ i, q i ≠ none → allowed d e i

instance (q : request) (d e : Bool) : Decidable (gate q d e) := by
  unfold gate
  infer_instance

theorem prepend_mixed (d s : Bool) (z : Projection) :
    (Kind.mixed s).prepend d z = .ask d 0 := rfl

theorem marked_iff (s d t : Bool) (u : Kind) (i : Fin 8) :
    markedPlan s d t u i = .ask d 0 ↔ allowed d (decide (u = .chain 0)) i := by
  cases d <;> fin_cases i <;>
    simp [markedPlan, planOf, allowed, prepend_mixed, from_left, from_right, root_ne] <;>
    split_ifs <;> simp [shift_zero_ask]

theorem gate_iff (s d t : Bool) (u : Kind) (q : request) :
    enabled (markedPlan s d t u) q ∧ child (markedPlan s d t u) q d = q ↔
    gate q d (decide (u = .chain 0)) := by
  rw [same_iff]
  simp only [gate, marked_iff]

theorem gate_weaken {q : request} {d : Bool} (h : gate q d false) : gate q d true := by
  intro i hi
  have h' := h i hi
  simp [allowed] at h' ⊢
  tauto

theorem no_both {q : request} (hne : q ≠ free) :
    ¬ (gate q false false ∧ gate q true false) := by
  rintro ⟨hl, hr⟩
  apply hne
  funext i
  by_contra hi
  have h₁ := hl i hi
  have h₂ := hr i hi
  simp [allowed] at h₁ h₂
  omega

end P306.Query
