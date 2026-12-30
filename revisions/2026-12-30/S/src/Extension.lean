import RestartLaw

namespace P306.Revision
open P306.Tree P306.State
open scoped Classical
noncomputable section

theorem unplug (fs : List Frame) (t : Tree) (h : (plug fs t).legal) : t.legal := by
  induction fs with
  | nil => exact h
  | cons f fs ih =>
    apply ih
    cases hd : f.dir <;> simp [plug, Frame.put, hd, legal] at h <;> tauto

theorem top_fill (fs : List Frame) (c : Bool) :
    (plug fs (node c nil nil)).rootIs (topLabel fs c) := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    simp only [plug,topLabel,Frame.put]
    split <;> rfl

theorem next_move (p : State) (h : ¬ doneAt p.path) (s : Stop)
    (hs : p.acceptsStop s) : ∃ m : Move p.label, (p.push h m).acceptsStop s := by
  obtain ⟨u,hu,he⟩ := hs
  cases u with
  | nil =>
    rw [List.append_nil] at hu
    exact (h (hu ▸ s.first.1)).elim
  | cons f fs =>
    obtain ⟨b,d,t⟩ := f
    change b = p.label at he
    subst b
    have hl := Query.fill_legal s
    rw [Query.fill,hu,plug_append] at hl
    have hz := unplug _ _ hl
    let c := topLabel fs s.label
    have hr := top_fill fs s.label
    have ok : t.legal ∧ (if d then c ≠ p.label else t.accepts p.label) := by
      cases d
      · simp [plug,Frame.put,legal] at hz
        exact ⟨hz.2.1,hz.2.2⟩
      · simp [plug,Frame.put,legal] at hz
        refine ⟨hz.1,?_⟩
        have h' := hz.2.2
        change c ≠ p.label
        unfold c
        cases e : plug fs (node s.label nil nil) <;> rw [e] at hr h' <;>
          simp [rootIs,accepts] at hr h'
        exact hr ▸ h'
    exact ⟨⟨d,t,c,ok.1,ok.2⟩,fs,by simp [push,Move.frame,hu],rfl⟩

/-- The discounted mass of a stopped state counts precisely itself. -/
theorem terminal (z : ℝ) (p : State) (h : doneAt p.path) : value z p = stake z p := by
  let s : Stop := ⟨p.path,p.label,⟨h,p.early⟩,p.valid⟩
  have hs : p.acceptsStop s := ⟨[],by simp [s],rfl⟩
  rw [value,tsum_eq_single s]
  · exact if_pos hs
  · intro t ht
    apply if_neg
    rintro ⟨xs,e,he⟩
    have emp := t.first.2 _ _ e h
    subst xs
    rw [List.append_nil] at e
    change t.label = p.label at he
    apply ht
    cases t
    simp_all [s]

theorem extension_sum {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1)
    (p : State) (h : ¬ doneAt p.path) :
    HasSum (fun m : Move p.label => value z (p.push h m)) (value z p) := by
  let f := fun (m : Move p.label) (s : Stop) => inside z (p.push h m) s
  have hf (m) (s) : 0 ≤ f m s := inside_pos hz _ _
  have point (s : Stop) : HasSum (fun m => f m s) (inside z p s) := by
    by_cases hs : p.acceptsStop s
    · obtain ⟨m,hm⟩ := next_move p h s hs
      have unique (k) (hk : k ≠ m) : f k s = 0 :=
        if_neg (fun he => hk (State.unique p h s k m he hm))
      rw [show inside z p s = f m s by simp [inside,hs,f,hm]]
      exact hasSum_single (f:=fun k => f k s) m unique
    · have he (m) : f m s = 0 := if_neg (fun e => hs (parent p h m s e))
      simp [he,inside,hs]
  have bound : Summable (fun m => value z (p.push h m)) :=
    summable_of_sum_le (fun m => tsum_nonneg (inside_pos hz (p.push h m))) (part hz hu p h)
  have sm : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (f:=Function.uncurry f) (fun x => hf x.1 x.2)).mpr
      ⟨fun m => inside_sum hz hu (p.push h m),bound⟩
  apply bound.hasSum_iff.mpr
  change (∑' m, ∑' s, f m s) = _
  rw [← Summable.tsum_comm (f:=f) sm]
  exact tsum_congr fun s => (point s).tsum_eq

theorem push_mass (p : State) (h : ¬doneAt p.path) (hp : value 1 p = stake 1 p)
    (m : Move p.label) : value 1 (p.push h m) = stake 1 (p.push h m) := by
  have sub := (extension_sum zero_le_one le_rfl p h).sub ((wtotal p.label).mul_left (stake 1 p))
  rw [hp,mul_one,sub_self] at sub
  have le := sub.summable.le_tsum m (fun k _ =>
    sub_nonneg.mpr (by rw [← stake_child 1 p h]; exact Renewal.state_lower _))
  rw [sub.tsum_eq, ← stake_child 1 p h] at le
  exact le_antisymm (sub_nonpos.mp le) (Renewal.state_lower _)

theorem exists_extension (p : State) : ∃ s, p.acceptsStop s := by
  by_contra! hn
  have h := Renewal.state_lower p
  have hp : 0 < stake 1 p :=
    div_pos (pow_pos (mul_pos ratio_root.1 one_pos) _) (by norm_num)
  have he : value 1 p = 0 := by simp [value,inside,hn]
  exact hp.not_ge (he ▸ h)

theorem reach_prefix (s : Stop) (n : ℕ) (hn : n ≤ s.path.length) :
    ∃ p : State, p.acceptsStop s ∧ p.path.length = n ∧ value 1 p = stake 1 p := by
  induction n with
  | zero =>
    let b := topLabel s.path s.label
    refine ⟨start b, ⟨s.path,rfl,rfl⟩,rfl,?_⟩
    rw [Renewal.start_value]
    simp [stake,start,cost]
  | succ n ih =>
    obtain ⟨p,hp,he,hv⟩ := ih (by omega)
    have hnd : ¬doneAt p.path := by
      intro hd
      obtain ⟨xs,hx,_⟩ := hp
      have := s.first.2 _ _ hx hd
      rw [hx,this,List.append_nil,he] at hn
      omega
    obtain ⟨m,hm⟩ := next_move p hnd s hp
    exact ⟨p.push hnd m,hm,by simp [push,he],push_mass p hnd hv m⟩

theorem prefix_mass (p : State) : value 1 p = stake 1 p := by
  obtain ⟨s,u,hu,hc⟩ := exists_extension p
  obtain ⟨q,⟨v,hv,hd⟩,he,hq⟩ := reach_prefix s p.path.length (by rw [hu,List.length_append]; omega)
  have e := hv.symm.trans hu
  have ep := List.append_inj_left e he
  rw [ep] at e
  have ev := List.append_cancel_left e
  subst v
  have eq : q = p := by
    have el := hd.symm.trans hc
    cases p
    cases q
    simp_all only
  exact eq ▸ hq

theorem prefix_conditional (p : State) (h : ¬doneAt p.path) (m : Move p.label) :
    value 1 (p.push h m) / value 1 p = m.weight 1 := by
  rw [prefix_mass,prefix_mass,stake_child]
  exact mul_div_cancel_left₀ _ (div_ne_zero
    (pow_ne_zero _ (mul_ne_zero ratio_root.1.ne' one_ne_zero)) (by norm_num))

end
end P306.Revision
