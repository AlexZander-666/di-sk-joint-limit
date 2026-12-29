import Counts
import Mass
import Mathlib.Tactic.FinCases

namespace P306
open P306.Tree Finset
namespace Tail
variable {α β : Type}

/-- At most one point in 2^h starts with h positive signs. -/
def Safe (s : Finset α) (w : α → List Bool) : Prop :=
  ∀ h : ℕ, (s.filter (fun x => h ≤ run (w x))).card * 2^h ≤ s.card

theorem run_le (u : List Bool) : run u ≤ u.length := by
  induction u with
  | nil => exact le_rfl
  | cons b u ih => cases b <;> simp [run, ih]

theorem run_append (u v : List Bool) :
    run (u ++ v) = if run u < u.length then run u else u.length + run v := by
  induction u with
  | nil => simp [run]
  | cons b u ih =>
    cases b
    · simp [run]
    simp [run, ih]
    split <;> omega

theorem Safe.pair {s : Finset α} {t : Finset β} {u : α → List Bool} {v : β → List Bool}
    (hu : Safe s u) (hv : Safe t v) {m : ℕ} (hm : ∀ x ∈ s, (u x).length = m) :
    Safe (s ×ˢ t) (fun p => u p.1 ++ v p.2) := by
  intro h
  have sub : ((s ×ˢ t).filter (fun p => h ≤ run (u p.1 ++ v p.2))) ⊆
      ((s.filter (fun x => min h m ≤ run (u x))) ×ˢ
        (t.filter (fun y => h-m ≤ run (v y)))) := by
    rintro ⟨x,y⟩ he
    simp only [mem_filter, mem_product] at he ⊢
    rw [run_append, hm x he.1.1] at he
    have := run_le (u x)
    rw [hm x he.1.1] at this
    split at he <;> exact ⟨⟨he.1.1,by omega⟩, he.1.2, by omega⟩
  refine (Nat.mul_le_mul_right _ (card_le_card sub)).trans ?_
  rw [card_product, card_product, show (2:ℕ)^h = 2^(min h m) * 2^(h-m) by
    rw [← pow_add, show min h m + (h-m) = h by omega], mul_mul_mul_comm]
  exact Nat.mul_le_mul (hu _) (hv _)

theorem Safe.cover [DecidableEq β] {s : Finset α} {t : Finset β} {u : α → List Bool} {v : β → List Bool}
    (hu : Safe s u) (f : α → β) (hc : s.card ≤ t.card)
    (hf : ∀ y ∈ t, ∃ x ∈ s, f x = y ∧ run (v y) ≤ run (u x)) : Safe t v := by
  intro h
  have sub : t.filter (fun y => h ≤ run (v y)) ⊆
      (s.filter (fun x => h ≤ run (u x))).image f := by
    intro y he
    obtain ⟨hy,hy'⟩ := mem_filter.mp he
    obtain ⟨x,hx,rfl,hxy⟩ := hf y hy
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy'.trans hxy⟩,rfl⟩
  exact (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_image_le)).trans ((hu h).trans hc)

theorem safe_blocks [DecidableEq α] {s : Finset ℕ} {f : ℕ → Finset α} {u : α → List Bool}
    (hd : (s : Set ℕ).PairwiseDisjoint f) (hf : ∀ i ∈ s, Safe (f i) u) :
    Safe (s.biUnion f) u := by
  intro h
  rw [filter_biUnion, card_biUnion hd]
  exact (Nat.mul_le_mul_right _ card_biUnion_le).trans (by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i hi => hf i hi h))

theorem safe_sign : Safe (univ : Finset Bool) (fun b => [b]) := by
  intro h
  match h with
  | 0 => simp
  | 1 => decide
  | k + 2 =>
    have h : ∀ b : Bool, ¬ k+2 ≤ run [b] := by intro b; cases b <;> simp [run]
    simp [h]

theorem safe_nil {u : Tree → List Bool} (h : u nil = []) : Safe {nil} u := by
  intro k
  cases k <;> simp [filter_singleton, h, run]

@[simp] theorem length_pre (t : Tree) (b : Bool) : (t.pre b).length = t.count := by
  induction t <;> cases b <;> simp_all [pre, count] <;> omega

@[simp] theorem length_ino (t : Tree) (b : Bool) : (t.ino b).length = t.count := by
  induction t <;> cases b <;> simp_all [ino, count] <;> omega

@[simp] theorem length_post (t : Tree) (b : Bool) : (t.post b).length = t.count := by
  induction t <;> cases b <;> simp_all [post, count] <;> omega

noncomputable def block (i j : ℕ) := nodeBlock true i j ∪ nodeBlock false i j

theorem mem_block {i j : ℕ} {t : Tree} :
    t ∈ block i j ↔ ∃ b l r, l ∈ trees i ∧ r ∈ rights b j ∧ node b l r = t := by
  simp only [block, mem_union, mem_nodeBlock]
  constructor
  · rintro (h|h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  · rintro ⟨(_|_),h⟩
    · exact Or.inr h
    · exact Or.inl h

theorem tree_blocks (n : ℕ) :
    trees (n+1) = (range (n+1)).biUnion (fun i => block i (n-i)) := by
  rw [trees_union _ (by omega), roots_blocks, roots_blocks]
  ext t
  simp only [block, mem_union, mem_biUnion]
  grind

theorem disjoint_blocks (n : ℕ) :
    (↑(range (n+1)) : Set ℕ).PairwiseDisjoint (fun i => block i (n-i)) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro t hi hj
  obtain ⟨b,l, r, hl, _, rfl⟩ := mem_block.mp hi
  obtain ⟨b',l', r', hl', _, he⟩ := mem_block.mp hj
  cases he
  exact hij ((mem_trees.mp hl).2.symm.trans (mem_trees.mp hl').2)

theorem card_block (i j : ℕ) :
    (block i j).card = 2 * (trees i).card * (rights true j).card := by
  have hd : Disjoint (nodeBlock true i j) (nodeBlock false i j) := by
    apply Finset.disjoint_left.mpr
    intro t hi hj
    obtain ⟨l,r,_,_,rfl⟩ := mem_nodeBlock.mp hi
    obtain ⟨l',r',_,_,he⟩ := mem_nodeBlock.mp hj
    cases he
  have he : (rights false j).card = (rights true j).card := by
    exact_mod_cast (card_rights false j).trans (card_rights true j).symm
  rw [block, card_union_of_disjoint hd, card_nodeBlock, card_nodeBlock, he]
  ring

abbrev top (t : Tree) := t.pre false
abbrev inL (t : Tree) := t.ino false
abbrev inR (t : Tree) := t.ino true
abbrev postL (t : Tree) := t.post false
abbrev postR (t : Tree) := t.post true

/-- Negative root on the right. In left-first inorder only its left part can contribute. -/
theorem right_inL (j : ℕ) (ih : ∀ i < j, Safe (trees i) inL) :
    Safe (rights true j) inL := by
  cases j with
  | zero => simpa [rights] using (safe_nil (u := inL) rfl)
  | succ j =>
    simp only [rights, Nat.succ_ne_zero, if_false, Bool.not_true, roots_blocks]
    apply safe_blocks (blocks_disjoint false j)
    intro i hi
    let empty : Tree → List Bool := fun _ => []
    have h : Safe (rights false (j-i)) empty := by
      intro k
      cases k <;> simp [empty, run]
    apply ((ih i (mem_range.mp hi)).pair h
      (m := i) (fun t ht => by simpa [inL] using (mem_trees.mp ht).2)).cover
        (fun p => node false p.1 p.2)
    · rw [card_product, card_nodeBlock]
    · intro t ht
      obtain ⟨l,r,hl,hr,rfl⟩ := mem_nodeBlock.mp ht
      exact ⟨(l,r),mem_product.mpr ⟨hl,hr⟩,rfl, by simp [inL, ino, run_stop, empty]⟩

theorem flip_right {j : ℕ} {r : Tree} (h : r ∈ rights false j) :
    r.flipSign ∈ rights true j := by
  simpa using (show r.flipSign ∈ rights (!false) j from by
    rw [mem_rights, flip_legal, flip_count, flip_accepts]
    exact mem_rights.mp h)

def withSign (b : Bool) (r : Tree) : Tree := if b then r else r.flipSign

theorem undoSign {b : Bool} {r : Tree} {j : ℕ} (hr : r ∈ rights b j) :
    ∃ s ∈ rights true j, withSign b s = r ∧ (b = true → s = r) := by
  cases b
  · exact ⟨r.flipSign, flip_right hr, flip_twice _, by simp⟩
  · exact ⟨r,hr,rfl,fun _ => rfl⟩

theorem forward (n : ℕ) : Safe (trees n) top ∧ Safe (trees n) inL := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [trees_zero]; exact ⟨safe_nil rfl, safe_nil rfl⟩
    | succ n =>
      rw [tree_blocks]
      constructor
      · apply safe_blocks (disjoint_blocks n)
        intro i hi
        have hleft := (ih i (mem_range.mp hi)).1
        have he : Safe (rights true (n-i)) (fun _ => []) := by
          intro k
          cases k <;> simp [run]
        have hs := (safe_sign.pair hleft (m := 1) (by simp)).pair he
          (m := i+1) (fun p hp => by simp [top, (mem_trees.mp (mem_product.mp hp).2).2])
        apply hs.cover (fun p => node p.1.1 p.1.2 (withSign p.1.1 p.2))
        · simp [card_block]
        · intro t ht
          obtain ⟨b,l,r,hl,hr,rfl⟩ := mem_block.mp ht
          obtain ⟨s,hs,he,_⟩ := undoSign hr
          refine ⟨((b,l),s), mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,hl⟩,hs⟩,
            by simp [he], ?_⟩
          cases b
          · simp [top, pre, run]
          · have hh := p_pos_node l r (mem_rights.mp hr).2
            simpa [top, p, run] using hh.le
      · apply safe_blocks (disjoint_blocks n)
        intro i hi
        have hleft := (ih i (mem_range.mp hi)).2
        have hright := right_inL (n-i) (fun j hj => (ih j (by omega)).2)
        have hs := (hleft.pair safe_sign (m := i)
          (fun t ht => by simp [inL, (mem_trees.mp ht).2])).pair hright
          (m := i+1) (fun p hp => by simp [inL, (mem_trees.mp (mem_product.mp hp).1).2])
        apply hs.cover (fun p => node p.1.2 p.1.1 (withSign p.1.2 p.2))
        · simp [card_block, mul_comm]
        · intro t ht
          obtain ⟨b,l,r,hl,hr,rfl⟩ := mem_block.mp ht
          obtain ⟨s,hs,he,htrue⟩ := undoSign hr
          refine ⟨((l,b),s), mem_product.mpr ⟨mem_product.mpr ⟨hl,mem_univ _⟩,hs⟩,
            by simp [he], ?_⟩
          cases b
          · simp [inL, ino, run_stop]
          · simp [inL, ino, htrue rfl]

/-- For reverse visits the parent is forced as soon as the right tree is nonempty. -/
def parentOf : Tree → Bool
  | nil => false
  | node c _ _ => !c

theorem card_block_pos (i j : ℕ) (hj : 0 < j) :
    (block i j).card = (trees i).card * (trees j).card := by
  have he : (trees j).card = 2 * (rights true j).card := by
    have hl : ((trees j).card : ℝ) = 2 * (rights true j).card := by
      rw [card_trees j hj, card_rights, if_neg hj.ne', zero_add]
    exact_mod_cast hl
  rw [card_block, he]
  ring

theorem forced {b : Bool} {r : Tree} {j : ℕ} (hj : 0 < j) (hr : r ∈ rights b j) :
    r ∈ trees j ∧ r ≠ nil ∧ parentOf r = b := by
  obtain ⟨h,k⟩ := mem_rights.mp hr
  refine ⟨mem_trees.mpr h,?_⟩
  cases r with
  | nil => exact (hj.ne h.2).elim
  | node c l r => cases c <;> cases b <;> simp_all [parentOf, accepts]

theorem reverse_block (w : Tree → List Bool) (leftFirst rootFirst : Bool)
    (hlen : ∀ t, (w t).length = t.count)
    (hzero : ∀ b l, w (node b l nil) = if rootFirst then [b] ++ w l else w l ++ [b])
    (hpos : ∀ l r, r ≠ nil → run (w (node (parentOf r) l r)) ≤
      run (if leftFirst then w l ++ w r else w r ++ w l))
    (i j : ℕ) (hi : Safe (trees i) w) (hj : Safe (trees j) w) :
    Safe (block i j) w := by
  have li : ∀ t ∈ trees i, (w t).length = i := fun t ht => (hlen t).trans (mem_trees.mp ht).2
  have lj : ∀ t ∈ trees j, (w t).length = j := fun t ht => (hlen t).trans (mem_trees.mp ht).2
  by_cases hz : j = 0
  · subst j
    cases rootFirst
    · apply (hi.pair safe_sign li).cover (fun p => node p.2 p.1 nil)
      · simp [card_block, rights, mul_comm]
      · intro t ht
        obtain ⟨b,l,r,hl,hr,rfl⟩ := mem_block.mp ht
        have : r = nil := by simpa [rights] using hr
        subst r
        exact ⟨(l,b), mem_product.mpr ⟨hl,mem_univ _⟩,rfl,by simp [hzero]⟩
    · apply (safe_sign.pair hi (m := 1) (by simp)).cover (fun p => node p.1 p.2 nil)
      · simp [card_block, rights]
      · intro t ht
        obtain ⟨b,l,r,hl,hr,rfl⟩ := mem_block.mp ht
        have : r = nil := by simpa [rights] using hr
        subst r
        exact ⟨(b,l),mem_product.mpr ⟨mem_univ _,hl⟩,rfl,by simp [hzero]⟩
  · have hp := Nat.pos_of_ne_zero hz
    cases leftFirst
    · apply (hj.pair hi lj).cover (fun p => node (parentOf p.1) p.2 p.1)
      · simp [card_block_pos i j hp, mul_comm]
      · intro t ht
        obtain ⟨b,l,r,hl,hr,rfl⟩ := mem_block.mp ht
        obtain ⟨hr',hne,rfl⟩ := forced hp hr
        exact ⟨(r,l),mem_product.mpr ⟨hr',hl⟩,rfl,hpos _ _ hne⟩
    · apply (hi.pair hj li).cover (fun p => node (parentOf p.2) p.1 p.2)
      · simp [card_block_pos i j hp]
      · intro t ht
        obtain ⟨b,l,r,hl,hr,rfl⟩ := mem_block.mp ht
        obtain ⟨hr',hne,rfl⟩ := forced hp hr
        exact ⟨(l,r),mem_product.mpr ⟨hl,hr'⟩,rfl,hpos _ _ hne⟩

theorem backwards (w : Tree → List Bool) (leftFirst rootFirst : Bool)
    (hnil : w nil = []) (hlen : ∀ t, (w t).length = t.count)
    (hzero : ∀ b l, w (node b l nil) = if rootFirst then [b] ++ w l else w l ++ [b])
    (hpos : ∀ l r, r ≠ nil → run (w (node (parentOf r) l r)) ≤
      run (if leftFirst then w l ++ w r else w r ++ w l))
    (n : ℕ) : Safe (trees n) w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [trees_zero]; exact safe_nil hnil
    | succ n =>
      rw [tree_blocks]
      apply safe_blocks (disjoint_blocks n)
      intro i hi
      exact reverse_block w leftFirst rootFirst hlen hzero hpos i (n-i)
        (ih i (mem_range.mp hi)) (ih _ (by omega))

theorem run_prefix (u v : List Bool) : run u ≤ run (u ++ v) := by
  have := run_le u
  rw [run_append]
  split <;> omega

theorem safe_inR (n : ℕ) : Safe (trees n) inR := by
  apply backwards inR false true rfl (by simp [inR]) (by simp [inR, ino])
  intro l r hr
  cases r with
  | nil => contradiction
  | node c a b =>
    cases c
    · simp [inR, ino, parentOf, run_stop]
    · change run (_ ++ false :: _) ≤ run (_ ++ _)
      rw [run_stop]
      exact run_prefix _ _

theorem safe_postL (n : ℕ) : Safe (trees n) postL := by
  apply backwards postL true false rfl (by simp [postL]) (by simp [postL, post])
  intro l r hr
  cases r with
  | nil => contradiction
  | node c a b =>
    cases c
    · simp [postL, post, parentOf]
      simp only [← List.append_assoc, run_stop, le_refl]
    · change run ((_ ++ _) ++ [false]) ≤ run (_ ++ _)
      rw [run_stop]

theorem safe_postR (n : ℕ) : Safe (trees n) postR := by
  apply backwards postR false false rfl (by simp [postR]) (by simp [postR, post])
  intro l r hr
  cases r with
  | nil => contradiction
  | node c a b =>
    cases c
    · simp [postR, post, parentOf]
      simp only [← List.append_assoc, run_stop, le_refl]
    · change run ((_ ++ _) ++ [false]) ≤ run (_ ++ _)
      rw [run_stop]

theorem five {t : Tree} (ht : t.legal) {h : ℕ} (hi : ∃ i : Fin 8, h ≤ t.X i) :
    h ≤ run (top t) ∨ h ≤ run (inL t) ∨ h ≤ run (inR t) ∨
      h ≤ run (postL t) ∨ h ≤ run (postR t) := by
  obtain ⟨hq,hb,hb'⟩ := t.breadth_recovery ht
  obtain ⟨i,hi⟩ := hi
  fin_cases i
  · exact Or.inl hi
  · exact Or.inl (le_trans (show h ≤ t.q from hi) hq)
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hi)))
  · change h ≤ t.bfs false at hi
    rw [hb] at hi
    exact Or.inl (le_trans hi (min_le_left _ _))
  · change h ≤ t.bfs true at hi
    rw [hb'] at hi
    exact Or.inl (le_trans hi hq)

theorem finite_card_tail (n h : ℕ) :
    ((trees n).filter (fun t => ∃ i : Fin 8, h ≤ t.X i)).card * 2^h ≤
      5 * (trees n).card := by
  let E (u : Tree → List Bool) := (trees n).filter (fun t => h ≤ run (u t))
  have sub : (trees n).filter (fun t => ∃ i : Fin 8, h ≤ t.X i) ⊆
      E top ∪ (E inL ∪ (E inR ∪ (E postL ∪ E postR))) := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    simpa only [mem_union,E,mem_filter,ht,true_and] using five (mem_trees.mp ht).1 he
  have hu := (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add le_rfl ((card_union_le _ _).trans
      (add_le_add le_rfl ((card_union_le _ _).trans
        (add_le_add le_rfl (card_union_le _ _)))))))
  refine (Nat.mul_le_mul_right (2^h) hu).trans ?_
  simp only [Nat.add_mul, E]
  have h1 := (forward n).1 h
  have h2 := (forward n).2 h
  have h3 := safe_inR n h
  have h4 := safe_postL n h
  have h5 := safe_postR n h
  omega
end Tail

theorem finite_tail (n h : ℕ) (hn : 0 < n) :
    finiteLaw n {x | ∃ i : Fin 8, h ≤ x i} ≤ 5 / 2^h := by
  have hp : 0 < ((trees n).card : ℝ) := by
    rw [card_trees n hn]
    exact mul_pos (by norm_num) (ha.toRec.pos hn)
  simp only [finiteLaw, Set.mem_ofPred_eq]
  rw [div_le_div_iff₀ hp (pow_pos (by norm_num) _)]
  exact_mod_cast Tail.finite_card_tail n h

end P306
