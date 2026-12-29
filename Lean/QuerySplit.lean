import QueryStraight
namespace P306.Query
open Q2
noncomputable section

def side (u : Kind × Kind) (d : Bool) := if d then u.2 else u.1

theorem no_chain_ask (s d : Bool) (n : ℕ) (u : Kind) (i : Fin 8) :
    (if d then planOf s u (.chain n) else planOf s (.chain n) u) i ≠ .ask d 0 := by
  cases d <;> fin_cases i <;> simp [planOf, from_left, from_right, root_ne,
    shift_zero_ask, show ∀ d z, (Kind.chain n).prepend d z = z.shift n by intros; rfl]
  all_goals split_ifs <;> simp [shift_zero_ask]

variable {q : request} {z : request → solution ℝ} {s : Bool} {u : Kind × Kind}

theorem same_mixed (hne : q ≠ free) (d : Bool)
    (h : enabled (planOf s u.1 u.2) q ∧ child (planOf s u.1 u.2) q d = q) :
    ∃ t, side u d = .mixed t := by
  cases he : side u d with
  | mixed t => exact ⟨t, rfl⟩
  | chain n =>
    exfalso
    apply hne
    funext i
    by_contra hi
    have hh := same_iff.mp h i hi
    cases d
    · change u.1 = .chain n at he
      rw [he] at hh
      exact no_chain_ask s false n u.2 i hh
    · change u.2 = .chain n at he
      rw [he] at hh
      exact no_chain_ask s true n u.1 i hh

def sameTerm (z : request → solution ℝ) (q : request) (d : Bool) (u : Kind × Kind) : mass :=
  match side u d with
  | .chain _ => 0
  | .mixed t => product rho.val (signed (z q) t) (keep q d (side u (!d)))

theorem product_comm (x y : mass) (r : ℝ) : product r x y = product r y x := by
  ext <;> simp only [product] <;> ring

theorem sameTerm_eq (hne : q ≠ free) (hz : z free = dualVal base)
    (s d : Bool) (u : Kind × Kind) :
    sameTerm z q d u =
    if enabled (planOf s u.1 u.2) q ∧ child (planOf s u.1 u.2) q d = q
    then fullTerm z q s u else 0 := by
  cases he : side u d with
  | chain n =>
    rw [if_neg]
    · simp [sameTerm, he]
    · intro h
      obtain ⟨t,ht⟩ := same_mixed hne d h
      simp [he] at ht
  | mixed t =>
    have hp : planOf s u.1 u.2 = markedPlan s d t (side u (!d)) := by
      cases d <;> simp [side, markedPlan] at he ⊢ <;> rw [he]
    simp only [hp, gate_iff]
    by_cases hg : gate q d (decide (side u (!d) = .chain 0))
    · obtain ⟨hen, hc⟩ := (gate_iff s d t _ _).mpr hg
      rw [← hp] at hen hc
      have hr := sibling_free hc
      rw [if_pos hg, sameTerm, he]
      simp only [keep, if_pos hg, fullTerm, if_pos hen]
      cases d
      · change u.1 = .mixed t at he
        simp only [Bool.not_false] at hr
        rw [hc, hr]
        change product _ _ (weight _ _ _ _ u.2) = _
        cases eu : u.2 <;> simp [weight, hz, he]
      · change u.2 = .mixed t at he
        simp only [Bool.not_true] at hr
        rw [hc, hr, product_comm]
        change product _ (weight _ _ _ _ u.1) _ = _
        cases eu : u.1 <;> simp [weight, hz, he]
    · simp [sameTerm, he, keep, hg, product]

theorem split_term (hne : q ≠ free) (hz : z free = dualVal base)
    (s : Bool) (u : Kind × Kind) :
    fullTerm z q s u = lowerTerm val z q s u +
      (sameTerm z q false u + sameTerm z q true u) := by
  rw [sameTerm_eq hne hz s false, sameTerm_eq hne hz s true]
  let p := planOf s u.1 u.2
  by_cases hen : enabled p q
  · by_cases hl : child p q false = q
    · have hr : child p q true ≠ q := by
        have hf : child p q true = free := sibling_free hl
        exact hf ▸ Ne.symm hne
      simp [lowerTerm, show planOf s u.1 u.2 = p by rfl, hen, hl, hr]
    · by_cases hr : child p q true = q
      · simp [lowerTerm, show planOf s u.1 u.2 = p by rfl, hen, hl, hr]
      · simp [lowerTerm, fullTerm, show planOf s u.1 u.2 = p by rfl, hen, hl, hr]
  · simp [lowerTerm, fullTerm, show planOf s u.1 u.2 = p by rfl, hen]

end
end P306.Query
