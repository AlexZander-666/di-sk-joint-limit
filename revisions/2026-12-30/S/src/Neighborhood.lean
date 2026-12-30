import StepTail
namespace P306.Revision
open P306.Tree Finset Filter Topology
open scoped Classical
noncomputable section

/-- Keep levels 0 through k-1. At level k all children are erased. -/
def cap : ℕ → Tree → Tree
  | 0,_ => nil
  | _+1,nil => nil
  | k+1,node b l r => node b (cap k l) (cap k r)

theorem finite_caps (k : ℕ) : (Set.range (cap k)).Finite := by
  induction k with
  | zero =>
    have h : Set.range (cap 0) ⊆ {nil} := by rintro _ ⟨t,rfl⟩; rfl
    exact (Set.finite_singleton _).subset h
  | succ k ih =>
    let F := fun x : Bool × Tree × Tree => node x.1 x.2.1 x.2.2
    have hs := (Set.finite_univ (α:=Bool)).prod (ih.prod ih)
    apply ((hs.image F).insert nil).subset
    rintro _ ⟨t,rfl⟩
    cases t with
    | nil => exact Set.mem_insert _ _
    | node b l r =>
      exact Or.inr ⟨(b,cap k l,cap k r),⟨Set.mem_univ _,⟨l,rfl⟩,⟨r,rfl⟩⟩,rfl⟩

theorem exact_side (t u : Tree) (k : ℕ) (h : t.count < k) (e : cap k t = cap k u) :
    t = u := by
  induction k generalizing t u with
  | zero => omega
  | succ k ih =>
    cases t <;> cases u <;> simp only [cap,reduceCtorEq,node.injEq] at e
    · rfl
    · simp only [count] at h
      exact Tree.node.injEq _ _ _ _ _ _ |>.mpr ⟨e.1,ih _ _ (by omega) e.2.1,ih _ _ (by omega) e.2.2⟩

theorem recover_caps (fs : List Frame) (t u : Tree) (k : ℕ) (hk : cost fs < k)
    (he : cap k (plug fs t) = cap k u) : ∃ v, u = plug fs v := by
  induction fs generalizing k u with
  | nil => exact ⟨u,rfl⟩
  | cons f fs ih =>
    rw [cost] at hk
    cases k with
    | zero => omega
    | succ k =>
      cases u with
      | nil => cases hd : f.dir <;> simp [plug,Frame.put,hd,cap] at he
      | node b l r =>
        cases hd : f.dir <;> simp only [plug,Frame.put,hd,Bool.false_eq_true,
          if_true,if_false,cap,node.injEq] at he
        · obtain ⟨v,hv⟩ := ih l k (by omega) he.2.1
          have hr := exact_side _ _ _ (by omega : f.side.count < k) he.2.2
          exact ⟨v,by simp [plug,Frame.put,hd,hv,he.1,hr]⟩
        · obtain ⟨v,hv⟩ := ih r k (by omega) he.2.2
          have hl := exact_side _ _ _ (by omega : f.side.count < k) he.2.1
          exact ⟨v,by simp [plug,Frame.put,hd,hv,he.1,hl]⟩

theorem determined (s : Stop) (t u : Tree) (k : ℕ) (hk : cost s.path < k)
    (ht : t.legal) (hr : t.rootIs s.label) (hu : u.legal)
    (he : cap k (plug s.path t) = cap k u) : u.X = s.seen := by
  obtain ⟨v,rfl⟩ := recover_caps _ _ _ k hk he
  exact (same_vector s.path v t s.first.1 hu (s.valid t ht hr)).trans (s.seen_eq t ht hr)

theorem eventually_determined {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, 1-δ < ∑' s, Stop.restrict (fun s => cost s.path < k) s := by
  have hs : HasSum Stop.mass 1 := Stop.summable_mass.hasSum_iff.mpr stop_total
  obtain ⟨F,hF⟩ := (hs.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) hδ))).exists
  filter_upwards [eventually_ge_atTop (F.sup (fun s => cost s.path) + 1)] with k hk
  let P := fun s : Stop => cost s.path < k
  refine lt_of_lt_of_le hF ?_
  refine le_trans ?_ ((Stop.rsum P).sum_le_tsum F (fun s _ => Stop.rpos _ s))
  apply sum_le_sum
  intro s hs'
  have hp : P s := Nat.lt_of_succ_le ((Nat.succ_le_succ
    (le_sup (f:=fun t => cost t.path) hs')).trans hk)
  exact le_of_eq (if_pos hp).symm

end
end P306.Revision
