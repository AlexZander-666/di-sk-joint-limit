import Mirror
namespace P306.Revision.Finite
open P306.Tree
noncomputable section

def catL : Tree → Tree → Tree
  | nil,t => t
  | node b l r,t => node b (catL l t) r

def forced (b : Bool) : Tree → Bool
  | nil => b
  | node c _ _ => !c

def turn : Tree → Tree
  | nil => nil
  | node b l r => catL (turn l) (node (forced b (turn r)) nil (turn r))

@[simp] theorem catL_nil (t : Tree) : catL t nil = t := by
  induction t <;> simp_all [catL]
theorem catL_assoc (t u v : Tree) : catL (catL t u) v = catL t (catL u v) := by
  induction t <;> simp_all [catL]
theorem turn_cat (t u : Tree) : turn (catL t u) = catL (turn u) (turn t) := by
  induction t <;> simp_all [catL,turn,catL_assoc]
@[simp] theorem turn_nil (t : Tree) : turn t = nil ↔ t = nil := by
  cases t with
  | nil => simp [turn]
  | node b l r => rw [turn]; cases turn l <;> simp [catL]

theorem turn_sq (t : Tree) (ht : t.legal) : turn (turn t) = t := by
  induction t with
  | nil => rfl
  | node b l r il ir =>
    obtain ⟨hl,hr,ha⟩ := ht
    rw [turn,turn_cat,turn,il hl,ir hr]
    have e : forced (forced b (turn r)) r = b := by
      cases r with
      | nil => rfl
      | node c u v => cases c <;> cases b <;> simp_all [accepts,forced]
    rw [e]; rfl

theorem catL_legal (t u : Tree) (h : t.legal) (g : u.legal) : (catL t u).legal := by
  induction t <;> simp_all [catL,legal]
theorem turn_legal (t : Tree) (ht : t.legal) : (turn t).legal := by
  induction t with
  | nil => trivial
  | node b l r il ir =>
    rw [turn]
    refine catL_legal _ _ (il ht.1) ⟨trivial,ir ht.2.1,?_⟩
    cases turn r with
    | nil => trivial
    | node c => cases c <;> simp [forced,accepts]

theorem catL_count (t u : Tree) : (catL t u).count = t.count + u.count := by
  induction t <;> simp_all [count,catL]; omega
theorem turn_count (t : Tree) : (turn t).count = t.count := by
  induction t with
  | nil => rfl
  | node b l r il ir => rw [turn,catL_count]; simp [count,il,ir]; omega

theorem catL_post (t u : Tree) :
    (catL t u).post false = u.post false ++ t.post false := by
  induction t <;> simp_all [catL,post]

theorem catL_one (t : Tree) (b : Bool) :
    catL t (node b nil nil) = node b t nil → 
    catL (node b t nil) (node b nil nil) = node b (node b t nil) nil := by
  intro e
  rw [catL,e]

theorem turn_plain (t : Tree) (ht : t.legal) (hn : ¬neg t) :
    turn t = t ∧ catL t plusLeaf = node true t nil := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | node b l r il ir =>
    simp only [neg,not_or] at hn
    have hb : b = true := by cases b <;> simp_all
    subst b
    have h : r = nil := by
      have hh := ht.2.2
      cases r with
      | nil => rfl
      | node c => cases c <;> simp_all [accepts,neg]
    subst r
    obtain ⟨x,y⟩ := il ht.1 hn.2.1
    rw [turn,x]
    exact ⟨y,catL_one l true y⟩

theorem prefix_run {x y : List Bool} (h : run x = run y) (z : List Bool) :
    run (z ++ x) = run (z ++ y) := by
  induction z with
  | nil => exact h
  | cons b z ih => cases b <;> simp [run,ih]

theorem turn_run (t : Tree) (ht : t.legal) (z : List Bool) :
    run ((turn t).post false ++ z) = run (t.ino true ++ z) := by
  induction t generalizing z with
  | nil => rfl
  | node b l r il ir =>
    obtain ⟨hl,hr,ha⟩ := ht
    rw [turn,catL_post]
    simp only [post,ino,Bool.false_eq_true,if_false,if_true,List.nil_append,List.append_assoc,
      List.cons_append]
    rw [ir hr]
    by_cases h : neg r
    · exact fixed_neg ((word_neg true .middle r).mpr h) _ _
    · rw [(turn_plain r hr h).1]
      have e : forced b r = b := by
        cases r with
        | nil => rfl
        | node c => cases c <;> cases b <;> simp_all [forced,accepts]
      rw [e]
      simpa using prefix_run (il hl z) (r.ino true ++ [b])

theorem turn_values (t : Tree) (ht : t.legal) :
    (turn t).X 4 = t.X 3 ∧ (turn t).X 3 = t.X 4 := by
  have h (u : Tree) (hu : u.legal) : (turn u).X 4 = u.X 3 := by
    change run ((turn u).post false) = run (u.ino true)
    simpa using turn_run u hu []
  exact ⟨h t ht,by rw [← h (turn t) (turn_legal t ht),turn_sq t ht]⟩

end
end P306.Revision.Finite
