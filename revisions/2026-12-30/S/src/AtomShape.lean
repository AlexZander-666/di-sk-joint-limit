import Calculations
namespace P306.Revision
open P306.Tree P306.Query

theorem negative_kind (z : Tree) (h : z.rootIs false) (H : ℕ) :
    kind H z = .mixed false := by
  cases z <;> simp_all [rootIs,kind,sign,neg]

theorem forced_roots (s : Bool) (l r : Tree) (ht : (node s l r).legal)
    (he : (node s l r).X = x) : s = true ∧ l.rootIs false ∧ r.rootIs false := by
  have h₀ : (node s l r).p = 1 := congrFun he 0
  have h₂ : run ((node s l r).ino false) = 0 := congrFun he 2
  have h₃ : run ((node s l r).ino true) = 0 := congrFun he 3
  cases s with
  | false => contradiction
  | true =>
    rw [p_pos_node _ _ ht.2.2] at h₀
    refine ⟨rfl,?_,?_⟩
    · cases l with
      | nil => simp [ino,run] at h₂
      | node b a c =>
        cases b
        · rfl
        · simp [p,pre,run] at h₀
    · cases r with
      | nil => simp [ino,run] at h₃
      | node b a c =>
        cases b
        · rfl
        · exact False.elim (ht.2.2 rfl)

def leftReq : request := fun j =>
  if j.val = 0 ∨ j.val = 2 ∨ j.val = 4 then some 0 else none
def rightReq : request := fun j =>
  if j.val = 1 ∨ j.val = 3 ∨ j.val = 5 then some 0 else none

theorem atom_routes :
    let p := planOf true (.mixed false) (.mixed false)
    enabled p (atom x) ∧ child p (atom x) false = leftReq ∧
    child p (atom x) true = rightReq := by decide +kernel

theorem reduced (z : Tree) (h : z.rootIs false) :
    (Query.accepts leftReq z.X ↔ Query.accepts A₀ z.X) ∧
    (Query.accepts rightReq z.X ↔ Query.accepts B₀ z.X) := by
  have hz : z.X 0 = 0 ∧ z.X 1 = 0 := by
    cases z <;> simp_all [rootIs,X,p,q,pre,run]
  constructor <;> apply forall_congr' <;> intro i <;> fin_cases i <;>
    simp [leftReq,rightReq,A₀,B₀,hz]

/-- The two extra preorder requirements are automatic at negative roots. -/
theorem atom_iff (s : Bool) (l r : Tree) (ht : (node s l r).legal) :
    (node s l r).X = x ↔
    s = true ∧ l.rootIs false ∧ r.rootIs false ∧
      Query.accepts A₀ l.X ∧ Query.accepts B₀ r.X := by
  have core (hs : s = true) (hl : l.rootIs false) (hr : r.rootIs false) :
      (node s l r).X = x ↔ Query.accepts A₀ l.X ∧ Query.accepts B₀ r.X := by
    subst s
    rw [← accepts_atom, node_transfer (atom x) true l r (by decide +kernel) ht,
      negative_kind _ hl,negative_kind _ hr]
    obtain ⟨en,hL,hR⟩ := atom_routes
    simp only [en,hL,hR,(reduced _ hl).1,(reduced _ hr).2,true_and]
  constructor
  · intro he
    obtain ⟨hs,hl,hr⟩ := forced_roots _ _ _ ht he
    exact ⟨hs,hl,hr,(core hs hl hr).mp he⟩
  · rintro ⟨hs,hl,hr,he⟩
    exact (core hs hl hr).mpr he

theorem all_pair_examples (l r : Tree) (ht : (node true l r).legal)
    (hl : kind 4 l = .chain 2) (hr : kind 4 r = .mixed false) :
    Query.accepts checkPair (node true l r).X ↔ Query.accepts checkRight r.X := by
  rw [node_transfer checkPair true l r (by decide +kernel) ht,send_pair.1,hl,hr]
  obtain ⟨en,hL,hR⟩ := send_pair.2.2.2.1
  simp only [en,hL,hR,accepts_free,true_and]

end P306.Revision
