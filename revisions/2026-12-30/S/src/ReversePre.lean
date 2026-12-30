import Mirror
namespace P306.Revision.Finite
open P306.Tree
noncomputable section

def leaf (b : Bool) := node b nil nil
/-- Change only the final leaf in preorder. -/
def edit (g : Bool → Tree) : Tree → Tree
  | nil => nil
  | node c u v =>
    if v = nil then
      if u = nil then g c else node c (edit g u) nil
    else node c u (edit g v)
def L (b c : Bool) := node c (leaf b) nil
def R (b : Bool) (l : Tree) (c : Bool) := node c l (leaf b)
def add (b : Bool) (l r : Tree) :=
  if r = nil then if l = nil then leaf b else edit (L b) l
  else edit (R b l) r
def rev : Tree → Tree
  | nil => nil
  | node b l r => add b (rev l) (rev r)

theorem edit_root (g : Bool → Tree) (hg : ∀ b, (g b).rootIs b) (t : Tree) (b : Bool) :
    (edit g t).rootIs b ↔ t.rootIs b := by
  cases t with
  | nil => rfl
  | node c l r =>
    rw [edit]
    split_ifs
    · have h := hg c
      cases e : g c <;> rw [e] at h <;> simp_all [rootIs]
    all_goals rfl

theorem edit_ne (g : Bool → Tree) (hg : ∀ b, (g b).rootIs b) {t : Tree}
    (ht : t ≠ nil) : edit g t ≠ nil := by
  obtain ⟨b,hb⟩ : ∃ b, t.rootIs b := by cases t; contradiction; exact ⟨_,rfl⟩
  have h := (edit_root g hg _ _).mpr hb
  intro e; rw [e] at h; exact h

@[simp] theorem add_ne (b : Bool) (l r : Tree) : add b l r ≠ nil := by
  unfold add
  split_ifs
  · exact Tree.noConfusion
  · exact edit_ne (L b) (fun _ => rfl) (by assumption)
  · exact edit_ne (R b l) (fun _ => rfl) (by assumption)

@[simp] theorem rev_nil (t : Tree) : rev t = nil ↔ t = nil := by
  cases t <;> simp [rev]


theorem edit_inverse (t : Tree) (ht : t ≠ nil) (b : Bool) :
    rev (edit (L b) t) = node b (rev t) nil ∧
    ∀ x, rev (edit (R b x) t) = node b (rev x) (rev t) := by
  induction t with
  | nil => contradiction
  | node c u v iu iv =>
    by_cases hv : v = nil
    · subst v
      by_cases hu : u = nil
      · subst u; exact ⟨rfl, fun x => by simp [edit,R,leaf,rev,add]⟩
      · obtain ⟨h,g⟩ := iu hu
        constructor
        · simp [edit,hu,rev,h,add]
        · intro x
          simp [edit,hu,rev,g,add]
    · obtain ⟨h,g⟩ := iv hv
      constructor
      · simp [edit,hv,rev,h,add]
      · intro x
        simp [edit,hv,rev,g,add]

@[simp] theorem rev_sq (t : Tree) : rev (rev t) = t := by
  induction t with
  | nil => rfl
  | node b l r il ir =>
    rw [rev,add]
    split_ifs with h k
    · rw [← il,← ir,h,k]; rfl
    · rw [(edit_inverse _ k _).1,il,← ir,h]; rfl
    · rw [(edit_inverse _ h _).2,il,ir]

def lastOK (b : Bool) : Tree → Prop
  | nil => True
  | node c u v => if v = nil then if u = nil then c ≠ b else lastOK b u else lastOK b v

theorem edit_end (g : Bool → Tree) (b : Bool) (h : ∀ c d, lastOK d (g c) ↔ b ≠ d)
    (t : Tree) (ht : t ≠ nil) (hg : ∀ c, (g c).rootIs c) (d : Bool) :
    lastOK d (edit g t) ↔ b ≠ d := by
  induction t with
  | nil => contradiction
  | node c u v iu iv =>
    by_cases hv : v = nil
    · subst v
      by_cases hu : u = nil
      · simp [edit,hu,h]
      · simp [edit,lastOK,hu,edit_ne g hg hu,iu hu]
    · simp [edit,lastOK,hv,edit_ne g hg hv,iv hv]

theorem last_rev (t : Tree) (b : Bool) : lastOK b (rev t) ↔ t.accepts b := by
  cases t with
  | nil => exact Iff.rfl
  | node c l r =>
    rw [rev,add]
    split_ifs
    · exact Iff.rfl
    · exact edit_end (L c) c (by intros; simp [L,leaf,lastOK]) _ (by assumption) (fun _ => rfl) b
    · exact edit_end (R c (rev l)) c (by intros; simp [R,leaf,lastOK]) _ (by assumption) (fun _ => rfl) b

theorem edit_legal (g : Bool → Tree) (b : Bool) (hg : ∀ c, (g c).rootIs c)
    (h : ∀ c, c ≠ b → (g c).legal) (t : Tree) (hl : t.legal) (he : lastOK b t) :
    (edit g t).legal := by
  induction t with
  | nil => trivial
  | node c u v iu iv =>
    obtain ⟨hul,hvl,ha⟩ := hl
    by_cases hv : v = nil
    · subst v
      by_cases hu : u = nil
      · simp [lastOK,hu] at he
        simp [edit,hu,h c he]
      · simp [lastOK,hu] at he
        simp [edit,hu,legal,accepts,iu hul he]
    · simp [lastOK,hv] at he
      rw [edit,if_neg hv]
      refine ⟨hul,iv hvl he,?_⟩
      cases e : v with
      | nil => contradiction
      | node d l r =>
        have hr := (edit_root g hg (node d l r) d).mpr rfl
        rw [e] at ha
        cases ee : edit g (node d l r) <;> rw [ee] at hr <;> simp_all [rootIs,accepts]

theorem rev_legal (t : Tree) (ht : t.legal) : (rev t).legal := by
  induction t with
  | nil => trivial
  | node c l r il ir =>
    obtain ⟨hl,hr,ha⟩ := ht
    rw [rev,add]
    split_ifs
    · simp [leaf,legal,accepts]
    · have aux (u : Tree) (h : u.legal) : (edit (L c) u).legal := by
        induction u with
        | nil => trivial
        | node d x y ix iy =>
          obtain ⟨hx,hy,hy'⟩ := h
          rw [edit]; split_ifs
          · simp [L,leaf,legal,accepts]
          · exact ⟨ix hx,trivial,trivial⟩
          · refine ⟨hx,iy hy,?_⟩
            cases y with
            | nil => trivial
            | node e u v =>
              have hroot := (edit_root (L c) (fun _ => rfl) (node e u v) e).mpr rfl
              cases eq : edit (L c) (node e u v) <;> rw [eq] at hroot <;>
                simp_all [rootIs,accepts]
      exact aux _ (il hl)
    · exact edit_legal (R c (rev l)) c (fun _ => rfl)
        (fun d hd => ⟨il hl,by simp [leaf,legal,accepts],Ne.symm hd⟩)
        _ (ir hr) ((last_rev _ _).mpr ha)

theorem edit_word (g : Bool → Tree) (w : List Bool) (h : ∀ c, (g c).pre false = c :: w)
    (t : Tree) (ht : t ≠ nil) :
    (edit g t).pre false = t.pre false ++ w := by
  induction t with
  | nil => contradiction
  | node c u v iu iv =>
    by_cases hv : v = nil
    · subst v
      by_cases hu : u = nil
      · simp [edit,hu,h,pre]
      · simp [edit,hu,pre,iu hu]
    · simp [edit,hv,pre,iv hv]

theorem rev_word (t : Tree) : (rev t).pre false = t.post true := by
  induction t with
  | nil => rfl
  | node b l r il ir =>
    rw [rev,add]; split_ifs with h k
    · rw [(rev_nil _).mp h,(rev_nil _).mp k]; rfl
    · rw [edit_word (L b) [b] (fun _ => rfl) _ k,il,(rev_nil _).mp h]; rfl
    · rw [edit_word (R b (rev l)) ((rev l).pre false ++ [b]) (fun _ => rfl) _ h,il,ir]
      simp [post]

theorem rev_word' (t : Tree) : (rev t).post true = t.pre false := by
  rw [← rev_word,rev_sq]

theorem pre_counts (t : Tree) :
    (t.pre false).length = t.count ∧ (t.pre false).count false = omi t := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | node b l r il ir =>
    cases b <;> simp [pre,omi,count,il,ir] <;> omega

theorem post_counts (t : Tree) :
    (t.post true).length = t.count ∧ (t.post true).count false = omi t := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | node b l r il ir =>
    cases b <;> simp [post,omi,count,il,ir] <;> omega

theorem rev_counts (t : Tree) : (rev t).count = t.count ∧ omi (rev t) = omi t := by
  rw [← (pre_counts _).1,← (pre_counts _).2,rev_word]
  exact post_counts t

end
end P306.Revision.Finite
