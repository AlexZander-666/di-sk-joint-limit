import Extension
namespace P306.Revision
open P306.Renewal P306.State
open scoped Classical
noncomputable section
local notation "ρ" => (3 - 2 * Real.sqrt 2)

def absent {b : Bool} (d : Bool) (k : ℕ) (s : S b) :=
  ¬ hits d (s.val.path.take k)

theorem step_imp {b : Bool} {s : S b} {x : Joint b} (hc : covers s x)
    (d : Bool) (k : ℕ) (hm : absent d (k+1) s) :
    ¬ x.1.win d ∧ absent d k x.2 := by
  obtain ⟨u,he,_⟩ := hc
  have hl : k+1 ≤ s.val.path.length := by
    by_contra! h
    unfold absent at hm
    rw [List.take_of_length_le h.le] at hm
    exact hm (by cases d; exact s.val.first.1.1; exact s.val.first.1.2)
  unfold absent at hm
  rw [← List.take_append_of_le_length (l₂:=u) hl, ← he,List.take_succ_cons] at hm
  refine ⟨fun hw => hm ⟨x.1.frame,List.mem_cons_self,hw⟩,?_⟩
  rintro ⟨f,hf,hw⟩
  exact hm ⟨f,List.mem_cons_of_mem _ hf,hw⟩

theorem old_le_one {b : Bool} (A : S b → Prop) : oldEvent A ≤ 1 := by
  rw [oldEvent,← (total b).tsum_eq]
  apply Summable.tsum_le_tsum _ (Renewal.event_sum (total b).summable A) (total b).summable
  intro t
  split
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (Stop.mass_nonneg _)

theorem miss_bound (b d : Bool) (k : ℕ) :
    oldEvent (absent (b:=b) d k) ≤ (1-ρ)^k := by
  induction k generalizing b with
  | zero => rw [pow_zero]; exact old_le_one _
  | succ k ih =>
    let B := fun x : Joint b => ¬ x.1.win d ∧ absent d k x.2
    apply (lift_le _ B (fun _ _ hc => step_imp hc d k)).trans
    have hh := Renewal.event_sum (joint_total b).summable B
    have g := ((wtotal b).sub (gain_sum b d).hasSum).mul_right ((1-ρ)^k)
    have hp : 0 ≤ 1-ρ := by linarith [ratio_root.1,ratio_root.2.1]
    refine le_trans ?_ (show (1 - ∑' m, gained b d m) * (1-ρ)^k ≤ (1-ρ)^(k+1) by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (wins b d) _) (pow_nonneg hp _))
    rw [newEvent,hh.tsum_sigma,← g.tsum_eq]
    apply Summable.tsum_le_tsum _ hh.sigma g.summable
    intro m
    by_cases h : m.win d
    · simp [B,h,gained]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih m.next) (Move.weight_nonneg zero_le_one m)
        |>.trans_eq (by simp [gained,h]))
      rw [oldEvent,← tsum_mul_left]
      apply le_of_eq
      apply tsum_congr
      intro t
      by_cases ht : absent d k t <;> simp [B,h,ht,mass]

theorem step_tail (b : Bool) (k : ℕ) :
    oldEvent (fun s : S b => k < s.val.path.length) ≤ 2*(1-ρ)^k := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (miss_bound b false k) (miss_bound b true k))
  have e := Renewal.event_sum (total b).summable
  unfold oldEvent
  rw [← (e _).tsum_add (e _)]
  apply Summable.tsum_le_tsum _ (e _) ((e _).add (e _))
  intro s
  have imp (h : k < s.val.path.length) (h₁ : ¬absent false k s) (h₂ : ¬absent true k s) :
      False := by
    have hd : doneAt (s.val.path.take k) := ⟨not_not.mp h₁,not_not.mp h₂⟩
    have emp := s.val.first.2 _ _ (List.take_append_drop k s.val.path).symm hd
    have := congrArg List.length emp
    simp only [List.length_drop,List.length_nil] at this
    omega
  have hn := Stop.mass_nonneg s.val
  split_ifs <;> first | linarith | solve_by_elim

end
end P306.Revision
