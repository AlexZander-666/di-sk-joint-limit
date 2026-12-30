import ReversePre
namespace P306.Revision.Finite
open P306.Tree
noncomputable section
open scoped Classical

def front : Tree → List Tree
  | node true l r => r :: front l
  | _ => []
def base : Tree → Tree
  | node true l _ => base l
  | t => t
def pack : List Tree → Tree → Tree
  | [],u => u
  | r :: rs,u => node true (pack rs u) r

def slots (x : List Tree) := ∀ r ∈ x, r.legal ∧ r.accepts true
def slotSize (x : List Tree) := x.length + (x.map Tree.count).sum
def slotNeg (x : List Tree) := (x.map omi).sum
theorem pack_counts (x : List Tree) (u : Tree) :
    (pack x u).count = slotSize x + u.count ∧
    omi (pack x u) = slotNeg x + omi u := by
  induction x with
  | nil => simp [pack,slotSize,slotNeg]
  | cons r rs ih =>
    simp only [pack,count,omi,slotSize,slotNeg,List.length_cons,List.map_cons,
      List.sum_cons,if_true] at *
    omega

theorem pack_legal (x : List Tree) (u : Tree) :
    (pack x u).legal ↔ slots x ∧ u.legal := by
  induction x with
  | nil => simp [slots,pack]
  | cons r rs ih => simp [slots,pack,legal,ih]; tauto

theorem packed (t : Tree) :
    pack (front t) (base t) = t ∧ (base t).accepts true := by
  induction t with
  | nil => exact ⟨rfl,trivial⟩
  | node b l r il ir =>
    cases b
    · simp [base,front,pack,accepts]
    · simp [base,front,pack,il]

theorem unpack (x : List Tree) (u : Tree) (h : u.accepts true) :
    front (pack x u) = x ∧ base (pack x u) = u := by
  induction x with
  | nil =>
    cases u with
    | nil => exact ⟨rfl,rfl⟩
    | node b => cases b <;> simp_all [pack,accepts,front,base]
  | cons r rs ih => simp [front,base,pack,ih]

theorem pack_top (x : List Tree) (u : Tree) (hu : u.accepts true) (hx : slots x) :
    (pack x u).p = x.length := by
  induction x with
  | nil =>
    cases u with
    | nil => rfl
    | node b => cases b <;> simp_all [pack,p,pre,run,accepts]
  | cons r rs ih =>
    rw [pack,p_pos_node _ _ (hx r (by simp)).2,ih (fun t h => hx t (by simp [h]))]
    rfl

def io (t : Tree) := run (t.ino false)
theorem pack_io (x : List Tree) (l r : Tree) :
    io (pack x (node false l r)) = io l := by
  have aux (x : List Tree) (w : List Bool) :
      run ((pack x (node false l r)).ino false ++ w) = io l := by
    induction x generalizing w with
    | nil => simp [pack,ino,io,run_stop]
    | cons t ts ih => simp [pack,ino,ih]
  simpa [io] using aux x []

/-- Adding one plus just above the first minus, using that minus as right child,
increases both readings. Its image has no negative on the left chain. -/
def up : Tree → Tree
  | nil => plusLeaf
  | node false l r => node true nil (node false l r)
  | node true l r => node true (up l) r
def down : Tree → Tree
  | nil => nil
  | node _ l r => if l = nil then r else node true (down l) r

@[simp] theorem up_ne (t : Tree) : up t ≠ nil := by
  cases t with
  | nil => simp [up,plusLeaf]
  | node b => cases b <;> simp [up]
@[simp] theorem base_up (t : Tree) : base (up t) = nil := by
  induction t with
  | nil => rfl
  | node b l r il ir => cases b <;> simp [base,up,il]
@[simp] theorem down_up (t : Tree) : down (up t) = t := by
  induction t with
  | nil => rfl
  | node b l r il ir => cases b <;> simp [down,up,il]
theorem up_shape (t : Tree) (h : t.legal) :
    (up t).legal ∧ (up t).count = t.count + 1 ∧ omi (up t) = omi t ∧
      (up t).p = t.p + 1 ∧ io (up t) = io t + 1 := by
  have hw (u : Tree) : (up u).ino false = true :: u.ino false := by
    induction u with
    | nil => rfl
    | node b l r il ir => cases b <;> simp [ino,up,il]
  refine ⟨?_,?_,?_,?_,by simp [io,hw,run]⟩
  · induction t with
    | nil => simp [up,plusLeaf,legal,accepts]
    | node b l r il ir =>
      cases b
      · exact ⟨trivial,h,by simp [accepts]⟩
      · exact ⟨il h.1,h.2⟩
  · induction t with
    | nil => rfl
    | node b l r il ir => cases b <;> simp [up,count,il h.1] <;> omega
  · induction t with
    | nil => rfl
    | node b l r il ir => cases b <;> simp [up,omi,il h.1]
  · induction t with
    | nil => rfl
    | node b l r il ir =>
      cases b
      · rfl
      · rw [up,p_pos_node _ _ h.2.2,p_pos_node _ _ h.2.2,il h.1]

theorem up_down (t : Tree) (h : t.legal) (hn : t ≠ nil) (hb : base t = nil) :
    up (down t) = t ∧ (down t).legal := by
  induction t with
  | nil => contradiction
  | node b l r il ir =>
    cases b with
    | false => simp [base] at hb
    | true =>
      obtain ⟨hl,hr,ha⟩ := h
      by_cases he : l = nil
      · subst l
        simp only [down,if_true]
        refine ⟨?_,hr⟩
        cases r with
        | nil => rfl
        | node c => cases c <;> simp_all [up,accepts]
      · obtain ⟨hf,hg⟩ := il hl he hb
        rw [down,if_neg he,up,hf]
        exact ⟨rfl,hg,hr,ha⟩

end
end P306.Revision.Finite
