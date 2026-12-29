import QueryFull

namespace P306.Query
open Q2
noncomputable section

abbrev mass := ℝ × ℝ

def rights (s : Bool) (h : ℕ) : List Kind :=
  Kind.mixed (!s) :: (if s then [.chain 0] else chains h)

def lefts (h : ℕ) : List Kind := .mixed true :: .mixed false :: chains h

def keep (q : request) (d : Bool) (u : Kind) : mass :=
  if gate q d (decide (u = .chain 0)) then weight val (fun _ ↦ dualVal base) (height q) free u
  else 0

def kept (q : request) (d : Bool) : mass :=
  ((straight q d).val, (straightMarked q d).val)

theorem rho_lt_one : rho.val < 1 := by
  have h : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [rho_val]
  linarith

theorem height_pos {q : request} (hne : q ≠ free) : 0 < height q := by
  by_contra h
  apply hne
  funext i
  cases he : q i with
  | none => rfl
  | some n => have := lt_height he; omega

theorem chain_total (h : ℕ) :
    ((List.range (h+1)).map (fun n ↦ (chainWeight h n).val)).sum =
      1 + chainMass.val := by
  have hne : 1 - rho.val ≠ 0 := sub_ne_zero.mpr rho_lt_one.ne'
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]
  have he : (List.range h).map (fun n ↦ (chainWeight h n).val) =
      (List.range h).map (fun n ↦ rho.val ^ n) := by
    apply List.map_congr_left
    intro n hn
    simp [chainWeight, (List.mem_range.mp hn).ne]
  rw [he, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  clear he
  have hs : (∑ n ∈ Finset.range h, rho.val ^ n) * (1 - rho.val) = 1 - rho.val ^ h := by
    induction h with
    | zero => simp
    | succ h ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  simp only [chainWeight, if_true, val_div, val_pow, val_sub, val_one, chainMass_val]
  apply mul_right_cancel₀ hne
  rw [add_mul, add_mul, hs, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]
  ring

theorem keep_chains (q : request) (d : Bool) (hne : q ≠ free) :
    ((chains (height q)).map (keep q d)).sum =
      if gate q d false then (1 + chainMass.val, 0)
      else if gate q d true then (1,0) else 0 := by
  have he : 0 ≠ height q := (height_pos hne).ne
  by_cases h : gate q d false
  · have aux (e : Bool) : gate q d e := by cases e; exact h; exact gate_weaken h
    have sum (l : List ℕ) :
        (l.map fun n ↦ keep q d (.chain n)).sum =
        ((l.map fun n ↦ (chainWeight (height q) n).val).sum, 0) := by
      induction l with
      | nil => rfl
      | cons n l ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp [keep, aux, weight]
    rw [if_pos h, chains, List.map_map, Function.comp_def, sum, chain_total]
  · rw [if_neg h, chains, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, keep, h, weight, chainWeight, he]

theorem keep_mixed (q : request) (d t : Bool) :
    keep q d (.mixed t) = if gate q d false then
      (if t then tau.val - chainMass.val else tau.val, 1) else 0 := by
  cases t <;> simp [keep, weight, signed, dualVal, pairVal, base]

theorem keep_empty (q : request) (d : Bool) (hne : q ≠ free) :
    keep q d (.chain 0) = if gate q d true then (1,0) else 0 := by
  simp [keep, weight, chainWeight, (height_pos hne).ne]

theorem keep_lefts (q : request) (hne : q ≠ free) :
    product rho.val (1,0) (((lefts (height q)).map (keep q true)).sum) = kept q true := by
  simp only [lefts, List.map_cons, List.sum_cons, keep_mixed, keep_chains q true hne]
  by_cases h : gate q true false
  · simp [h, kept, straight, straightMarked, siblingTotal, siblingMarked, product]
    ring_nf; simp
  · by_cases e : gate q true true <;>
      simp [h, e, kept, straight, straightMarked, product]

theorem keep_rights (q : request) (s : Bool) (hne : q ≠ free) :
    product rho.val (1,0) (((rights s (height q)).map (keep q false)).sum) = kept q false := by
  cases s <;> simp only [rights, List.map_cons, List.sum_cons, keep_mixed, Bool.false_eq_true,
    if_false, if_true, keep_chains q false hne, keep_empty q false hne, List.map_nil, List.sum_nil]
  all_goals
    by_cases h : gate q false false
    · have e := gate_weaken h
      simp [h, e, kept, straight, straightMarked, siblingTotal, siblingMarked, product]; ring_nf; simp
    · by_cases e : gate q false true <;>
        simp [h, e, kept, straight, straightMarked, product]

end
end P306.Query
