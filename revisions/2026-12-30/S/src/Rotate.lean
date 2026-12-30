import SplitLeft

namespace P306.Revision.Finite
open P306.Tree
noncomputable section

def enc (t : Tree) := rev (mirror t)
def dec (t : Tree) := mirror (rev t)
@[simp] theorem enc_dec (t : Tree) : enc (dec t) = t := by simp [enc,dec]
@[simp] theorem dec_enc (t : Tree) : dec (enc t) = t := by simp [enc,dec]
theorem enc_ok (t : Tree) (h : t.legal) : (enc t).legal :=
  rev_legal _ (mirror_legal t h)
theorem dec_ok (t : Tree) (h : t.legal) : (dec t).legal :=
  mirror_legal _ (rev_legal t h)
theorem dec_spec (t : Tree) :
    (dec t).count = t.count ∧ omi (dec t) = omi t ∧ io (dec t) = t.p := by
  unfold dec io p
  rw [(mirror_counts _).1,(mirror_counts _).2,(mirror_words _).2,rev_word']
  simp [rev_counts]

/-- Two lists of plus slots, a distinguished minus and the residual data.
The second list is exposed by encoding the subtree below the minus. -/
def combine (x y : List Tree) (q r : Tree) :=
  pack x (node false (dec (pack y q)) r)
def flipCore (x : List Tree) (l r : Tree) :=
  combine (front (enc l)) x (base (enc l)) r

def swapAt : ℕ → Tree → Tree
  | 0,t => t
  | n+1,t =>
    match base t with
    | nil => if t = nil then nil else up (swapAt n (down t))
    | node _ l r => flipCore (front t) l r

theorem swap_combine (n : ℕ) (x y : List Tree) (q r : Tree) (hq : q.accepts true) :
    swapAt (n+1) (combine x y q r) = combine y x q r := by
  have hx := unpack x (node false (dec (pack y q)) r) (by simp [accepts])
  have hy := unpack y q hq
  rw [swapAt]
  simp only [combine,hx,flipCore,enc_dec,hy]

theorem combine_ok (x y : List Tree) (q r : Tree) :
    (combine x y q r).legal ↔
       slots x ∧ slots y ∧ q.legal ∧ r.legal ∧ r.accepts false := by
  have e (t : Tree) : (dec t).legal ↔ t.legal :=
    ⟨fun h => by simpa using enc_ok _ h,dec_ok t⟩
  rw [combine,pack_legal,legal,e,pack_legal]
  tauto

theorem combine_stats (x y : List Tree) (q r : Tree) (hq : q.accepts true)
    (h : (combine x y q r).legal) :
    (combine x y q r).p = x.length ∧ io (combine x y q r) = y.length := by
  obtain ⟨hx,hy,_⟩ := (combine_ok _ _ _ _).mp h
  rw [combine,pack_io,(dec_spec _).2.2]
  exact ⟨pack_top _ _ (by simp [accepts]) hx,pack_top _ _ hq hy⟩

theorem combine_counts (x y : List Tree) (q r : Tree) :
    (combine y x q r).count = (combine x y q r).count ∧
    omi (combine y x q r) = omi (combine x y q r) := by
  simp only [combine,(pack_counts _ _).1,(pack_counts _ _).2,count,omi,
    (dec_spec _).1,(dec_spec _).2.1]
  omega

theorem swap_up (n : ℕ) (t : Tree) :
    swapAt (n+1) (up t) = up (swapAt n t) := by
  rw [swapAt]; simp

theorem swap_spec (n : ℕ) (t : Tree) (h : t.legal) (hc : t.count ≤ n) :
    (swapAt n t).legal ∧ (swapAt n t).count = t.count ∧ omi (swapAt n t) = omi t ∧
    (swapAt n t).p = io t ∧ io (swapAt n t) = t.p ∧ swapAt n (swapAt n t) = t := by
  induction n generalizing t with
  | zero =>
    cases t with
    | nil => exact ⟨h,rfl,rfl,rfl,rfl,rfl⟩
    | node => simp [count] at hc
  | succ n ih =>
    by_cases hn : t = nil
    · subst t; have hz : swapAt (n+1) nil = nil := by rw [swapAt]; simp [base]
      rw [hz,hz]; exact ⟨h,rfl,rfl,rfl,rfl,rfl⟩
    cases hb : base t with
    | nil =>
      obtain ⟨he,hd⟩ := up_down t h hn hb
      have g := up_shape _ hd
      rw [he] at g
      have j := ih _ hd (by omega)
      have k := up_shape _ j.1
      have hsw : swapAt (n+1) t = up (swapAt n (down t)) := by
        rw [← swap_up,he]
      rw [hsw,swap_up,j.2.2.2.2.2,he]
      exact ⟨k.1,by omega,by omega,by omega,by omega,rfl⟩
    | node b l r =>
      have ha := (packed t).2
      rw [hb] at ha
      have bf : b = false := by simpa [accepts] using ha
      subst b
      let x := front t
      let y := front (enc l)
      let q := base (enc l)
      have hq : q.accepts true := (packed _).2
      have e : combine x y q r = t := by
        unfold combine x y q
        rw [(packed _).1,dec_enc,← hb,(packed _).1]
      have H : (combine x y q r).legal := e.symm ▸ h
      have G : (combine y x q r).legal := by
        rw [combine_ok] at H ⊢
        tauto
      have a := combine_stats x y q r hq H
      have c := combine_stats y x q r hq G
      have d := combine_counts x y q r
      rw [← e,swap_combine _ _ _ _ _ hq,swap_combine _ _ _ _ _ hq]
      exact ⟨G,d.1,d.2,c.1.trans a.2.symm,c.2.trans a.1.symm,rfl⟩

end
end P306.Revision.Finite
