import Gas
import Counts
import Move
import Mathlib.Analysis.SpecificLimits.Basic

namespace P306.Move
open P306.Tree
open scoped Classical
noncomputable section

local notation "ρ" => (3 - 2 * Real.sqrt 2)
local notation "τ" => (1 / Real.sqrt 2)

def weight {b : Bool} (s : ℝ) (m : Move b) : ℝ := (ρ*s)^(1+m.side.count)

theorem weight_nonneg {b : Bool} {s : ℝ} (hs : 0 ≤ s) (m : Move b) : 0 ≤ weight s m :=
  pow_nonneg (mul_nonneg ratio_root.1.le hs) _

/-- None continues right (forced next sign), some c continues left with sign c. -/
private def slot {b : Bool} (m : Move b) : Option Bool :=
  if m.dir then none else some m.next

private def choices (b : Bool) : Option Bool → ℕ → Finset Tree
  | none => trees
  | some _ => rights b

private def copies : Option Bool → ℝ
  | none => 2
  | some _ => 1

private theorem choices_card (b : Bool) (c : Option Bool) (n : ℕ) :
    ((choices b c n).card : ℝ) = (if n = 0 then 1 else 0) + copies c * a n := by
  cases c
  · exact card_trees_all n
  · simpa only [choices, copies, one_mul] using card_rights b n

private abbrev Pack (b : Bool) (c : Option Bool) := Σ n : ℕ, ↥(choices b c n)

private def unpack (b : Bool) (c : Option Bool) : Pack b c → Move b := by
  cases c with
  | none =>
    exact fun p => ⟨true, p.2.val, !b, (mem_trees.mp p.2.property).1, by simp⟩
  | some d =>
    exact fun p => ⟨false, p.2.val, d, (mem_rights.mp p.2.property).1.1,
      by simpa using (mem_rights.mp p.2.property).2⟩

private theorem unpack_slot (b : Bool) (c : Option Bool) (p : Pack b c) :
    slot (unpack b c p) = c := by cases c <;> rfl

private theorem unpack_count (b : Bool) (c : Option Bool) (p : Pack b c) :
    (unpack b c p).side.count = p.1 := by
  cases c
  · exact (mem_trees.mp p.2.property).2
  · exact (mem_rights.mp p.2.property).1.2

private theorem unpack_inj (b : Bool) (c : Option Bool) :
    Function.Injective (unpack b c) := by
  rintro ⟨n,t⟩ ⟨k,u⟩ e
  have h : n = k := (unpack_count b c ⟨n,t⟩).symm.trans
    ((congrArg (fun m => m.side.count) e).trans (unpack_count b c ⟨k,u⟩))
  subst k
  have htu : t.val = u.val := by
    cases c <;> exact congrArg Move.side e
  rw [Subtype.ext htu]

private theorem unpack_range {b : Bool} (c : Option Bool) (m : Move b)
    (h : slot m = c) : m ∈ Set.range (unpack b c) := by
  subst c
  obtain ⟨d,t,u,ok,rule⟩ := m
  cases d
  · have hacc : t.accepts b := by simpa using rule
    exact ⟨⟨t.count, t, mem_rights.mpr ⟨⟨ok,rfl⟩,hacc⟩⟩, rfl⟩
  · have he : u = !b := by cases b <;> cases u <;> simp_all
    subst u
    exact ⟨⟨t.count,t,mem_trees.mpr ⟨ok,rfl⟩⟩,rfl⟩

private def part {b : Bool} (c : Option Bool) (s : ℝ) (m : Move b) : ℝ :=
  if slot m = c then weight s m else 0

private theorem part_sum (b : Bool) (c : Option Bool) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasSum (part (b:=b) c s) (ρ*s*(1 + copies c * ∑' n, a n * (ρ*s)^n)) := by
  let r := ρ*s
  let v := fun n => ((choices b c n).card : ℝ) * r^(1+n)
  have hv : HasSum v (r*(1 + copies c * ∑' n, a n * r^n)) := by
    have h := ((hasSum_ite_eq (0 : ℕ) (1 : ℝ)).add
      ((ha.gas_summable hs0 hs1).hasSum.mul_left (copies c))).mul_left r
    apply h.congr_fun
    intro n
    dsimp [v, r]
    rw [choices_card, pow_add]
    by_cases hn : n = 0
    · subst n
      simp
    · rw [if_neg hn]
      ring
  have hz : ∀ m : Move b, m ∉ Set.range (unpack b c) → part c s m = 0 :=
    fun m hm => if_neg (fun h => hm (unpack_range c m h))
  apply ((unpack_inj b c).hasSum_iff hz).mp
  let f := part c s ∘ unpack b c
  have he : ∀ p : Pack b c, f p = r^(1+p.1) := by
    intro p
    simp only [f, Function.comp_apply, part, unpack_slot, ↓reduceIte, weight, unpack_count, r]
  have hl : ∀ n, HasSum (fun t : ↥(choices b c n) => f ⟨n,t⟩) (v n) := by
    intro n
    rw [show v n = ∑ t : ↥(choices b c n), f ⟨n,t⟩ by
      simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, v]]
    exact hasSum_fintype _
  apply hv.sigma_of_hasSum hl
  apply (summable_sigma_of_nonneg (f:=f) ?_).mpr
  · refine ⟨fun n => (hl n).summable, ?_⟩
    simpa only [fun n => (hl n).tsum_eq] using hv.summable
  · intro p
    rw [he]
    exact pow_nonneg (mul_nonneg ratio_root.1.le hs0) _

theorem hasSum_weight (b : Bool) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasSum (weight (b:=b) s) (ρ*s*(3 + 4 * ∑' n, a n * (ρ*s)^n)) := by
  have h := ((part_sum b none hs0 hs1).add (part_sum b (some true) hs0 hs1)).add
    (part_sum b (some false) hs0 hs1)
  convert h using 1
  · funext m
    unfold part
    cases slot m with
    | none => simp
    | some d => cases d <;> simp
  · simp only [copies]
    ring

private theorem right_empty {t : Tree} (h : t.accepts true) (hn : ¬neg t) :
    t = nil := by
  cases t with
  | nil => rfl
  | node b l r => cases b <;> simp_all [accepts, neg]

/-- The all-positive legal tree of a given size, if present, is unique. -/
theorem positive_unique {t u : Tree} (ht : t.legal) (hu : u.legal)
    (hn : ¬neg t) (hm : ¬neg u) (he : t.count = u.count) : t = u := by
  induction t generalizing u with
  | nil =>
    cases u
    · rfl
    · simp only [count] at he; omega
  | node b l r ih _ =>
    cases u with
    | nil => simp [count] at he
    | node c x y =>
      cases b
      · simp [neg] at hn
      cases c
      · simp [neg] at hm
      simp only [neg, Bool.true_eq_false, false_or, not_or] at hn hm
      obtain ⟨hl,_,hr⟩ := ht
      obtain ⟨hx,_,hy⟩ := hu
      have er := right_empty hr hn.2
      have ey := right_empty hy hm.2
      subst r y
      simp only [count, add_zero, Nat.add_left_cancel_iff] at he
      rw [ih hl hx hn.1 hm.1 he]

private theorem slot_side_inj {b : Bool} {m u : Move b}
    (hs : slot m = slot u) (ht : m.side = u.side) : m = u := by
  obtain ⟨d,t,i,_,hi⟩ := m
  obtain ⟨e,v,j,_,hj⟩ := u
  change t = v at ht
  subst v
  cases d <;> cases e <;> simp [slot] at hs
  · subst j
    rfl
  · have he : i = j := by cases b <;> cases i <;> cases j <;> simp_all
    subst j
    rfl

private def miss {b : Bool} (c : Option Bool) (m : Move b) :=
  if slot m = c ∧ ¬neg m.side then weight 1 m else 0

private theorem miss_nonneg {b : Bool} (c : Option Bool) (m : Move b) : 0 ≤ miss c m := by
  unfold miss
  split
  · exact weight_nonneg zero_le_one m
  · exact le_rfl

private theorem miss_summable (b : Bool) (c : Option Bool) :
    Summable (miss (b:=b) c) := by
  apply Summable.of_nonneg_of_le (miss_nonneg c) _ (hasSum_weight b zero_le_one le_rfl).summable
  intro m
  unfold miss
  split
  · exact le_rfl
  · exact weight_nonneg zero_le_one m

private theorem miss_bound (b : Bool) (c : Option Bool) :
    (∑' m : Move b, miss c m) ≤ ρ * (1 - ρ)⁻¹ := by
  have hr : ρ < 1 := by linarith only [ratio_root.2.1]
  have hg := (hasSum_geometric_of_lt_one ratio_root.1.le hr).mul_left ρ
  apply Real.tsum_le_of_sum_le (miss_nonneg c)
  intro S
  let T := S.filter (fun m => slot m = c ∧ ¬neg m.side)
  let idx := fun m : Move b => m.side.count
  have hi : Set.InjOn idx T := by
    intro m hm u hu e
    obtain ⟨_,hm1,hm2⟩ := Finset.mem_filter.mp hm
    obtain ⟨_,hu1,hu2⟩ := Finset.mem_filter.mp hu
    exact slot_side_inj (hm1.trans hu1.symm) (positive_unique m.ok u.ok hm2 hu2 e)
  have hfin : (∑ m ∈ S, miss c m) = ∑ i ∈ T.image idx, ρ * ρ ^ i := by
    rw [Finset.sum_image hi]
    unfold miss
    rw [← Finset.sum_filter]
    simp only [weight, mul_one, pow_add, pow_one, T, idx]
  rw [hfin, ← hg.tsum_eq]
  exact hg.summable.sum_le_tsum _ (fun i _ => mul_nonneg ratio_root.1.le
    (pow_nonneg ratio_root.1.le i))

private theorem good_sum (b : Bool) (c : Option Bool) :
    HasSum (fun m : Move b => part c 1 m - miss c m)
      (ρ * (1 + copies c * τ) - ∑' m : Move b, miss c m) := by
  have hp := part_sum b c zero_le_one le_rfl
  simp only [mul_one, ha.critical_tsum] at hp
  exact hp.sub (miss_summable b c).hasSum

private theorem geom_factor : (1-ρ)⁻¹ = 1/2 + τ ∧ 1/2 ≤ τ := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have ht : τ = Real.sqrt 2 / 2 := by
    apply (div_eq_iff (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne').2
    nlinarith
  have hr : ρ < 1 := by linarith only [ratio_root.2.1]
  rw [ht]
  constructor
  · rw [← one_div]
    apply (div_eq_iff (sub_pos.mpr hr).ne').mpr
    nlinarith
  · nlinarith [Real.sqrt_nonneg 2]

theorem win_lower (b d : Bool) :
    ρ ≤ ∑' m : Move b, if win d m then weight 1 m else 0 := by
  have hb (c : Option Bool) : (∑' m : Move b, miss c m) ≤ ρ * (1/2 + τ) := by
    rw [← geom_factor.1]
    exact miss_bound b c
  cases d
  · have he : (fun m : Move b => if win false m then weight 1 m else 0) =
        (fun m : Move b => part none 1 m - miss none m) := by
      funext m
      by_cases hn : neg m.side <;> cases h : m.dir <;> simp [win, h, part, miss, slot, hn]
    rw [he, (good_sum b none).tsum_eq]
    simp only [copies]
    linarith only [hb none, mul_le_mul_of_nonneg_left geom_factor.2 ratio_root.1.le]
  · have he : (fun m : Move b => if win true m then weight 1 m else 0) =
        (fun m : Move b => part (some true) 1 m - miss (some true) m +
          (part (some false) 1 m - miss (some false) m)) := by
      funext m
      by_cases hn : neg m.side <;> cases h : m.dir <;> cases k : m.next <;>
        simp [win, h, part, miss, slot, hn, k]
    rw [he, ((good_sum b (some true)).add (good_sum b (some false))).tsum_eq]
    simp only [copies]
    linarith only [hb (some true), hb (some false)]

end
end P306.Move
