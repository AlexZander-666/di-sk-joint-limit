import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

namespace P306.Query

abbrev request := Fin 8 → Option ℕ
abbrev vector := Fin 8 → ℕ

def free : request := fun _ ↦ none
def atom (x : vector) : request := fun i ↦ some (x i)
def accepts (q : request) (x : vector) := ∀ i, q i = none ∨ q i = some (x i)

instance (q : request) (x : vector) : Decidable (accepts q x) := by
  unfold accepts
  infer_instance

theorem accepts_atom (x y : vector) : accepts (atom x) y ↔ y = x := by
  simp only [accepts, atom, reduceCtorEq, false_or, Option.some.injEq]
  exact ⟨fun h ↦ (funext h).symm, fun h i ↦ by rw [h]⟩

theorem accepts_free (x : vector) : accepts free x := fun _ ↦ Or.inl rfl

def cost : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

def rank (q : request) : ℕ := ∑ i, cost (q i)
def height (q : request) : ℕ := Finset.univ.sup fun i ↦ cost (q i)

theorem cost_inj : Function.Injective cost := by
  intro x y h
  cases x <;> cases y <;> simp_all [cost]

theorem rank_zero (q : request) : rank q = 0 ↔ q = free := by
  rw [rank, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  exact ⟨fun h ↦ funext fun i ↦ cost_inj (h i (Finset.mem_univ _)),
    fun h i _ ↦ by rw [h]; rfl⟩

theorem lt_height {q : request} {i : Fin 8} {n : ℕ} (h : q i = some n) :
    n < height q := by
  have e : cost (q i) ≤ height q := Finset.le_sup (f := fun j ↦ cost (q j)) (Finset.mem_univ i)
  rw [h, cost] at e
  exact e

/-- Either a constant, or an offset followed by a single child. false = left. -/
inductive Projection where
  | base (n : ℕ)
  | ask (d : Bool) (offset : ℕ)
  deriving DecidableEq, Repr

namespace Projection

def read (x : Bool → ℕ) : Projection → ℕ
  | .base n => n
  | .ask d n => n + x d

def valid : Projection → Option ℕ → Bool
  | _, none => true
  | .base n, some t => decide (n = t)
  | .ask _ n, some t => decide (n ≤ t)

def pass (d : Bool) : Projection → Option ℕ → Option ℕ
  | .ask e n, some t => if d = e then some (t - n) else none
  | _, _ => none

theorem transfer (p : Projection) (t : Option ℕ) (x : Bool → ℕ) :
    t = none ∨ t = some (read x p) ↔
      valid p t = true ∧ ∀ d, pass d p t = none ∨ pass d p t = some (x d) := by
  cases t with
  | none => simp [valid, pass]
  | some t =>
    cases p with
    | base n => simp [valid, pass, read, eq_comm]
    | ask e n =>
      simp only [read, valid, pass, reduceCtorEq, false_or, Option.some.injEq, decide_eq_true_eq]
      constructor
      · intro h
        refine ⟨by omega, fun d ↦ ?_⟩
        by_cases he : d = e
        · subst d
          simp [h]
        · simp [he]
      · rintro ⟨h, h'⟩
        have e' := h' e
        simp only [if_true, reduceCtorEq, false_or, Option.some.injEq] at e'
        omega

theorem pass_le (p : Projection) (t : Option ℕ) (d : Bool) :
    cost (pass d p t) ≤ cost t := by
  cases p with
  | base => cases t <;> simp [pass, cost]
  | ask e n => by_cases h : d = e <;> cases t <;> simp [pass, h, cost]

theorem pass_exclusive {p : Projection} {t : Option ℕ} {d : Bool} (h : pass d p t ≠ none) :
    pass (!d) p t = none := by
  cases p <;> cases t <;> simp_all [pass]

theorem pass_same {p : Projection} {n : ℕ} {d : Bool}
    (h : pass d p (some n) = some n) (hv : valid p (some n) = true) :
    p = ask d 0 := by
  cases p with
  | base => simp [pass] at h
  | ask e k =>
    simp [pass, valid] at h hv
    obtain ⟨rfl, he⟩ := h
    rw [show k = 0 by omega]

end Projection

abbrev plan := Fin 8 → Projection

def child (p : plan) (q : request) (d : Bool) : request :=
  fun i ↦ (p i).pass d (q i)

def enabled (p : plan) (q : request) : Prop := ∀ i, (p i).valid (q i) = true

instance (p : plan) (q : request) : Decidable (enabled p q) := by
  unfold enabled
  infer_instance

def assemble (p : plan) (x : Bool → vector) : vector :=
  fun i ↦ (p i).read (fun d ↦ x d i)

theorem joint_transfer (p : plan) (q : request) (x : Bool → vector) :
    accepts q (assemble p x) ↔ enabled p q ∧ ∀ d, accepts (child p q d) (x d) := by
  simp only [accepts, assemble, Projection.transfer, enabled, child, forall_and]
  exact and_congr_right fun _ ↦ forall_comm

theorem child_le (p : plan) (q : request) (d : Bool) :
    rank (child p q d) ≤ rank q :=
  Finset.sum_le_sum fun i _ ↦ Projection.pass_le (p i) (q i) d

theorem child_height (p : plan) (q : request) (d : Bool) :
    height (child p q d) ≤ height q :=
  Finset.sup_le fun i hi ↦ le_trans (Projection.pass_le (p i) (q i) d)
    (Finset.le_sup (f := fun j ↦ cost (q j)) hi)

theorem child_rank_iff (p : plan) (q : request) (d : Bool) :
    rank (child p q d) = rank q ↔ child p q d = q := by
  constructor
  · intro h
    have e := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun i _ ↦ Projection.pass_le (p i) (q i) d)).mp h
    exact funext fun i ↦ cost_inj (e i (Finset.mem_univ _))
  · intro h
    rw [h]

theorem child_lt {p : plan} {q : request} {d : Bool} (h : child p q d ≠ q) :
    rank (child p q d) < rank q :=
  lt_of_le_of_ne (child_le ..) (mt (child_rank_iff ..).mp h)

theorem sibling_free {p : plan} {q : request} {d : Bool} (h : child p q d = q) :
    child p q (!d) = free := by
  funext i
  have he : (p i).pass d (q i) = q i := congrFun h i
  unfold child free
  cases hi : q i with
  | none => cases p i <;> rfl
  | some n =>
    rw [hi] at he
    exact Projection.pass_exclusive (by rw [he]; simp : (p i).pass d (some n) ≠ none)

theorem same_iff {p : plan} {q : request} {d : Bool} :
    enabled p q ∧ child p q d = q ↔ ∀ i, q i ≠ none → p i = .ask d 0 := by
  constructor
  · rintro ⟨hen, he⟩ i hi
    have hv := hen i
    have h : (p i).pass d (q i) = q i := congrFun he i
    cases e : q i with
    | none => exact False.elim (hi e)
    | some n =>
      rw [e] at hv h
      exact Projection.pass_same h hv
  · intro h
    constructor
    · intro i
      cases e : q i with
      | none => cases p i <;> rfl
      | some n => rw [h i (by simp [e])]; simp [Projection.valid]
    · funext i
      unfold child
      cases e : q i with
      | none => cases p i <;> rfl
      | some n => rw [h i (by simp [e])]; simp [Projection.pass]


def Below (q r : request) : Prop := ∀ i, cost (q i) ≤ cost (r i)

theorem child_below {q r : request} (hr : Below q r) (p : plan) (d : Bool) :
    Below (child p q d) r := fun i ↦ le_trans (Projection.pass_le ..) (hr i)

/-- At a specified coordinate t the exact number of options is t+2; a star stays a star. -/
theorem below_card (r : request) (S : Finset request) (h : ∀ q ∈ S, Below q r) :
    S.card ≤ ∏ i, (cost (r i) + 1) := by
  let code : {q // q ∈ S} → (∀ i, Fin (cost (r i) + 1)) :=
    fun q i ↦ ⟨cost (q.val i), Nat.lt_succ_of_le (h _ q.property i)⟩
  have hi : Function.Injective code := by
    intro q q' he
    exact Subtype.ext (funext fun i ↦ cost_inj (congrArg Fin.val (congrFun he i)))
  simpa only [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] using
    Fintype.card_le_of_injective code hi

end P306.Query
