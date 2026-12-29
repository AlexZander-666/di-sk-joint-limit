import PlanBase
namespace P306.Query
open P306.Tree
open scoped Classical
noncomputable section

theorem word_count (d : Bool) (o : Order) (t : Tree) :
    (word d o t).length = t.count := by
  induction t with
  | nil => cases o <;> rfl
  | node b l r ih jh =>
    cases d <;> cases o <;>
      simp [word, pre, ino, post, count] at ih jh ⊢ <;> omega

theorem run_ok (u v : List Bool) (h : false ∉ u) :
    run (u ++ v) = u.length + run v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    cases b <;> simp_all [run] ; omega

theorem read_shift (x : Bool → ℕ) (n : ℕ) (p : Projection) :
    (p.shift n).read x = n + p.read x := by
  cases p <;> simp [Projection.read, Projection.shift, Nat.add_assoc]

def rep (h : ℕ) (x : Bool → ℕ) (p : Projection) (w : List Bool) : Prop :=
  min (p.read x) h = min (run w) h

variable {h : ℕ} {x : Bool → ℕ} {p : Projection} {w : List Bool}

theorem base_rep : rep h x (.base 0) [] := rfl

theorem root_rep (b : Bool) (e : rep h x p w) :
    rep h x (rootStep b p) (b :: w) := by
  unfold rep at *
  cases b
  · rfl
  · simp only [rootStep, if_true, read_shift, run]
    omega

theorem child_rep (d : Bool) (t : Tree) (a : Bool) (o : Order)
    (hx : x d = run (word a o t)) (e : rep h x p w) :
    rep h x ((kind h t).prepend d p) (word a o t ++ w) := by
  unfold rep at *
  by_cases hn : neg t
  · have H := fixed_neg ((word_neg a o t).mpr hn) w []
    rw [List.append_nil] at H
    simp [kind, hn, Kind.prepend, Projection.read, hx, H]
  · have nh := mt (word_neg a o t).mp hn
    rw [run_ok _ _ nh, word_count]
    simp only [kind, if_neg hn, Kind.prepend, read_shift]
    omega

abbrev coord (l r : Tree) (i : Fin 8) (d : Bool) := subvector l r d i
theorem last_rep (d : Bool) (t : Tree) (a : Bool) (o : Order)
    (hx : x d = run (word a o t)) :
    rep h x ((kind h t).prepend d (.base 0)) (word a o t) := by
  simpa only [List.append_nil] using child_rep (h:=h) d t a o hx base_rep

theorem dfs_rep (b : Bool) (l r : Tree) (i : Fin 8) (hi : i.val < 6) (k : ℕ) :
    min (assemble (planOf b (kind k l) (kind k r)) (subvector l r) i) k =
      min ((node b l r).X i) k := by
  fin_cases i
  · exact root_rep b (child_rep (x:=coord l r 0) false l false .first rfl
      (last_rep true r false .first rfl))
  · exact root_rep b (child_rep (x:=coord l r 1) true r true .first rfl
      (last_rep false l true .first rfl))
  · exact child_rep (x:=coord l r 2) false l false .middle rfl
      (root_rep b (last_rep true r false .middle rfl))
  · exact child_rep (x:=coord l r 3) true r true .middle rfl
      (root_rep b (last_rep false l true .middle rfl))
  · have e := child_rep (x:=coord l r 4) (h:=k) false l false .last rfl
      (child_rep true r false .last rfl (root_rep b base_rep))
    simpa [rep, word, post, assemble, planOf, X] using e
  · have e := child_rep (x:=coord l r 5) (h:=k) true r true .last rfl
      (child_rep false l true .last rfl (root_rep b base_rep))
    simpa [rep, word, post, assemble, planOf, X] using e
  · contradiction
  · contradiction

theorem all_pos_bfs (l : Tree) (hl : l.legal) (hn : ¬neg l) (d : Bool) :
    l.bfs d = l.count := by
  have H (a : Bool) : run (l.pre a) = l.count := by
    have e := run_ok (word a .first l) [] (mt (word_neg a .first l).mp hn)
    rw [List.append_nil, word_count, run, Nat.add_zero] at e
    exact e
  obtain ⟨_,f,g⟩ := breadth_recovery l hl
  cases d
  · rw [f,p,q,H,H]; omega
  · rw [g,q,H]

theorem bfs_rep (b : Bool) (l r : Tree) (i : Fin 8) (hi : 6 ≤ i.val) (k : ℕ)
    (hk : 0 < k) (hl : (node b l r).legal) :
    min (assemble (planOf b (kind k l) (kind k r)) (subvector l r) i) k =
      min ((node b l r).X i) k := by
  have ii : i = 6 ∨ i = 7 := by omega
  cases b
  · rcases ii with rfl | rfl <;> rfl
  cases r with
  | nil =>
    have H (d : Bool) : (node true l nil).bfs d = l.bfs d + 1 := by
      cases d <;> simp [bfs, levels, run, joinRows]
    rcases ii with rfl | rfl <;>
      simp [assemble, planOf, kind_nil, read_shift, X, H, subvector]
    all_goals
      by_cases hn : neg l
      · simp [kind, hn, Kind.prepend, Projection.read, X]
        omega
      · simp [kind, hn, Kind.prepend, Projection.read, Projection.shift, all_pos_bfs l hl.1 hn]
        omega
  | node c u v =>
    have ne := hl.2.2
    cases c
    · have h1 := kind_zero hk (node false u v)
      simp only [reduceCtorEq] at h1
      rcases ii with rfl | rfl <;> cases l
      all_goals try cases ‹Bool›
      all_goals simp [assemble, planOf, kind_zero hk, kind_root hk, X, bfs, levels,
        joinRows, run, Projection.read]
    · contradiction

theorem node_transfer (q : request) (s : Bool) (l r : Tree) (hne : q ≠ free)
    (hl : (node s l r).legal) :
    accepts q (node s l r).X ↔
      let p := planOf s (kind (height q) l) (kind (height q) r)
      enabled p q ∧ accepts (child p q false) l.X ∧ accepts (child p q true) r.X := by
  have hp : 0 < height q := by
    by_contra! he
    apply hne
    funext i
    cases hg : q i with
    | none => rfl
    | some n => have := lt_height hg; omega
  let t := planOf s (kind (height q) l) (kind (height q) r)
  have he : accepts q (node s l r).X ↔ accepts q (assemble t (subvector l r)) := by
    apply forall_congr'
    intro i
    have hc : min (assemble t (subvector l r) i) (height q) =
        min ((node s l r).X i) (height q) := by
      by_cases hi : i.val < 6
      · exact dfs_rep s l r i hi _
      · exact bfs_rep s l r i (by omega) _ hp hl
    cases hg : q i with
    | none => simp
    | some n =>
      have h := lt_height hg
      simp only [reduceCtorEq, false_or, Option.some.injEq]
      omega
  rw [he, joint_transfer]
  simp only [Bool.forall_bool, subvector, Bool.false_eq_true, if_false, if_true, t]
end
end P306.Query
