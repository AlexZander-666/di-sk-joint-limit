import QuerySplit
namespace P306.Query
open Q2
noncomputable section

theorem branches_layout (s : Bool) (h : ℕ) :
    branches s h =
      (rights s h).map (fun r ↦ (Kind.mixed true,r)) ++
      (rights s h).map (fun r ↦ (Kind.mixed false,r)) ++
      (chains h).map (fun l ↦ (l,Kind.mixed (!s))) := by
  simp [branches, rights]

theorem chains_nodup (h : ℕ) : (chains h).Nodup :=
  List.Nodup.map (fun _ _ he ↦ Kind.chain.inj he) List.nodup_range

theorem mixed_not_mem_chains (s : Bool) (h : ℕ) : Kind.mixed s ∉ chains h := by
  simp [chains]

theorem rights_nodup (s : Bool) (h : ℕ) : (rights s h).Nodup := by
  cases s <;> simp [rights, chains_nodup, mixed_not_mem_chains]

theorem branches_nodup (s : Bool) (h : ℕ) : (branches s h).Nodup := by
  rw [branches_layout, List.nodup_append, List.nodup_append]
  refine ⟨⟨(rights_nodup _ _).map (fun _ _ e ↦ (Prod.mk.inj e).2),
    (rights_nodup _ _).map (fun _ _ e ↦ (Prod.mk.inj e).2), ?_⟩,
    (chains_nodup _).map (fun _ _ e ↦ (Prod.mk.inj e).1), ?_⟩
  · simp
  · simp [chains]; grind

theorem prod_sum (l : List Kind) (f : Kind → mass) (x : mass) :
    (l.map (fun k ↦ product rho.val x (f k))).sum =
      product 1 x (product rho.val (1,0) (l.map f).sum) := by
  induction l with
  | nil => ext <;> simp [product]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    ext <;> simp only [product, Prod.fst_add, Prod.snd_add] <;> ring

theorem left_sum (q : request) (hne : q ≠ free) (z : request → solution ℝ) (s : Bool) :
    ((branches s (height q)).map (sameTerm z q false)).sum =
      product 1 (signed (z q) true) (kept q false) +
      product 1 (signed (z q) false) (kept q false) := by
  rw [branches_layout]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
  have ez : ((chains (height q)).map fun l ↦ sameTerm z q false (l,.mixed (!s))).sum = 0 := by
    simp [chains, List.map_map, Function.comp_def, sameTerm, side]
  rw [ez, add_zero]
  change ((rights s (height q)).map (fun r ↦ product rho.val (signed (z q) true) (keep q false r))).sum +
    ((rights s (height q)).map (fun r ↦ product rho.val (signed (z q) false) (keep q false r))).sum = _
  rw [prod_sum, prod_sum, keep_rights _ _ hne]

theorem right_piece (q : request) (z : request → solution ℝ) (s t : Bool) :
    ((rights s (height q)).map fun r ↦ sameTerm z q true (.mixed t,r)).sum =
      product rho.val (signed (z q) (!s)) (keep q true (.mixed t)) := by
  cases s <;> simp [rights, chains, List.map_map, Function.comp_def, sameTerm, side]

theorem right_sum (q : request) (hne : q ≠ free) (z : request → solution ℝ) (s : Bool) :
    ((branches s (height q)).map (sameTerm z q true)).sum =
      product 1 (signed (z q) (!s)) (kept q true) := by
  rw [branches_layout]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, right_piece]
  rw [← keep_lefts _ hne, ← prod_sum, lefts, List.map_cons, List.map_cons,
    List.sum_cons, List.sum_cons, ← add_assoc]
  rfl

theorem lower_sum_eq (z : request → solution ℝ) (q : request) (s : Bool)
    (us : List (Kind × Kind)) :
    lowerSum val z q s us =
      (if s then (0,0) else ((twoChains q).val,0)) + (us.map (lowerTerm val z q s)).sum := by
  induction us with
  | nil => simp [lowerSum]
  | cons u us ih =>
    change lowerTerm val z q s u + lowerSum val z q s us = _
    rw [ih, List.map_cons, List.sum_cons, add_left_comm]

theorem full_sum_eq (z : request → solution ℝ) (hz : z free = dualVal base)
    (q : request) (hne : q ≠ free) (s : Bool) :
    fullSum z q s = lowerSum val z q s (branches s (height q)) +
      ((product 1 (signed (z q) true) (kept q false) +
        product 1 (signed (z q) false) (kept q false)) +
        product 1 (signed (z q) (!s)) (kept q true)) := by
  rw [fullSum, List.sum_toFinset _ (branches_nodup ..)]
  simp only [split_term hne hz, List.sum_map_add, left_sum q hne, right_sum q hne]
  simp only [lower_sum_eq, add_assoc]

theorem rows_to_recursions (z : request → solution ℝ) (hz : z free = dualVal base)
    (he : ∀ q, q ≠ free → ∀ s, signed (z q) s = fullSum z q s) : Recursions z := by
  constructor
  · exact hz
  · intro q hne
    apply Prod.ext
    · have e := congrArg Prod.fst ((he q hne true).trans (full_sum_eq z hz q hne true))
      simp only [Prod.fst_add, product, kept, signed, if_true, Bool.false_eq_true, if_false,
        Bool.not_true] at e
      rw [show (z q).1.1 = _ from e]
      simp only [RowKernel.augment, rhs, K₀, signs, RowKernel.map, val_add]
      ring
    · have e := congrArg Prod.fst ((he q hne false).trans (full_sum_eq z hz q hne false))
      simp only [Prod.fst_add, product, kept, signed, if_true, Bool.false_eq_true, if_false,
        Bool.not_false] at e
      rw [show (z q).1.2 = _ from e]
      simp only [RowKernel.augment, rhs, K₀, signs, RowKernel.map, val_add]
      ring
  · intro q hne
    apply Prod.ext
    · have e := congrArg Prod.snd ((he q hne true).trans (full_sum_eq z hz q hne true))
      simp only [Prod.snd_add, product, kept, signed, if_true, Bool.false_eq_true, if_false,
        Bool.not_true] at e
      rw [show (z q).2.1 = _ from e]
      simp only [RowKernel.augment, rhs, K₀, K₁, signs, RowKernel.map, val_add]
      ring
    · have e := congrArg Prod.snd ((he q hne false).trans (full_sum_eq z hz q hne false))
      simp only [Prod.snd_add, product, kept, signed, if_true, Bool.false_eq_true, if_false,
        Bool.not_false] at e
      rw [show (z q).2.2 = _ from e]
      simp only [RowKernel.augment, rhs, K₀, K₁, signs, RowKernel.map, val_add]
      ring

end
end P306.Query
