import Theorem

namespace P306.Revision
open P306.Tree Finset Filter Topology
open scoped Classical
noncomputable section

/-- Reading one specified path backwards never needs a size assumption. -/
theorem plug_inj (fs : List Frame) : Function.Injective (plug fs) := by
  induction fs with
  | nil => exact fun _ _ h => h
  | cons f fs ih =>
    intro x y h
    apply ih
    cases hd : f.dir <;> simpa [plug, Frame.put, hd] using h

theorem one_path (s : Stop) (n : ℕ) :
    ((s.fiber n).card : ℝ) = a (n - cost s.path) := by
  rw [Stop.fiber, card_image_of_injective _ (plug_inj _), card_roots]

theorem one_path_mass (s : Stop) (n : ℕ) (h : cost s.path < n) :
    ((s.fiber n).card : ℝ) / (trees n).card = a (n - cost s.path) / (2*a n) ∧
    s.mass ≤ ((s.fiber n).card : ℝ) / (trees n).card := by
  have hn : 0 < n := by omega
  rw [one_path, card_trees n hn]
  refine ⟨rfl, ?_⟩
  rw [le_div_iff₀ (mul_pos (by norm_num) (ha.toRec.pos hn)), Stop.mass]
  exact le_trans (le_of_eq (by ring)) (ha.toRec.lower h)

/-- The threshold uses the original n at every step, including the last one. -/
theorem step_sizes (a : List Frame) (f : Frame) (r : List Frame) (x : Tree)
    (n : ℕ) (hn : (plug (a ++ f :: r) x).count = n)
    (h : 2 * cost (a ++ f :: r) < n) :
    (plug r x).count = n - cost (a ++ [f]) ∧
    n < 2 * (plug r x).count ∧ 2 * f.side.count < n := by
  simp only [count_plug, cost_append, cost] at hn h ⊢
  omega

theorem strict_cutoff (n D : ℕ) : 2 * D < n ↔ D < (n + 1) / 2 := by omega

def short (n : ℕ) (E : Set Result) :=
  ∑' s, Stop.restrict (fun s => 2 * cost s.path < n ∧ s.seen ∈ E) s

theorem common (n : ℕ) (hn : 0 < n) (E : Set Result) :
    short n E ≤ finiteLaw n E ∧ short n E ≤ Stop.law E := by
  let P (s : Stop) := 2 * cost s.path < n ∧ s.seen ∈ E
  constructor
  · apply Real.tsum_le_of_sum_le (Stop.rpos P)
    intro F
    simp only [Stop.restrict, ← sum_filter]
    apply Stop.dominate n hn E
    intro s hs
    simp only [Finset.mem_filter] at hs
    exact hs.2
  · apply Summable.tsum_le_tsum _ (Stop.rsum P) (Stop.rsum _)
    intro s
    simp only [Stop.restrict]
    split
    · next h => rw [if_pos h.2]
    · exact Stop.rpos (fun t => t.seen ∈ E) s

theorem transfer_symmetry {α : Type*} (f g : Result → α) (D : Set α)
    (h : ∀ n : ℕ, 0 < n → finiteLaw n (f ⁻¹' D) = finiteLaw n (g ⁻¹' D)) :
    Stop.law (f ⁻¹' D) = Stop.law (g ⁻¹' D) := by
  have aux (n : ℕ) (hn : 0 < n) :
      |Stop.law (f ⁻¹' D) - Stop.law (g ⁻¹' D)| ≤ 2 * totalVariation n := by
    have h₁ := abs_le.mp (event_le_tv n hn (f ⁻¹' D))
    rw [h n hn] at h₁
    have h₂ := abs_le.mp (event_le_tv n hn (g ⁻¹' D))
    rw [abs_le]
    constructor <;> linarith
  have z := ge_of_tendsto (tv_zero.const_mul 2) (eventually_atTop.2 ⟨1, fun n hn => aux n hn⟩)
  rw [mul_zero] at z
  exact sub_eq_zero.mp (abs_nonpos_iff.mp z)

local notation "ρ" => (3 - 2 * Real.sqrt 2)
theorem threshold_value : 16 / ρ ^ 2 = 272 + 192 * Real.sqrt 2 := by
  rw [div_eq_iff (pow_ne_zero 2 ratio_root.1.ne')]
  ring_nf
  rw [show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by
        rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)],
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem threshold (m : ℕ) (hm : 1 ≤ m) :
    min 1 (4 / (ρ * Real.sqrt m)) = 1 ↔ m ≤ 543 := by
  have hp : 0 < ρ * Real.sqrt m :=
    mul_pos ratio_root.1 (Real.sqrt_pos.2 (by exact_mod_cast hm))
  have hl : 271 / 192 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hu : Real.sqrt 2 < 272 / 192 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [min_eq_left_iff, le_div_iff₀ hp, one_mul,
    ← sq_le_sq₀ hp.le (by norm_num), mul_pow, Real.sq_sqrt (by positivity), mul_comm,
    ← le_div_iff₀ (pow_pos ratio_root.1 2), show (4:ℝ)^2 = 16 by norm_num, threshold_value]
  constructor
  · intro h
    have e : (m : ℝ) < 544 := by linarith
    have : m < 544 := by exact_mod_cast e
    omega
  · intro h
    have : (m : ℝ) ≤ 543 := by exact_mod_cast h
    linarith

theorem common_total (n : ℕ) (E : Set Result) :
    short n E + short n Eᶜ + Stop.excess n = 1 := by
  unfold short Stop.excess
  rw [← (Stop.rsum _).tsum_add (Stop.rsum _), ← ((Stop.rsum _).add
    (Stop.rsum _)).tsum_add (Stop.rsum _), ← stop_total]
  apply tsum_congr
  intro s
  simp only [Stop.restrict,Set.mem_compl_iff]
  split_ifs <;> grind

theorem remainders (n : ℕ) (hn : 0 < n) (E : Set Result) :
    finiteLaw n E - short n E ∈ Set.Icc 0 (Stop.excess n) ∧
    Stop.law E - short n E ∈ Set.Icc 0 (Stop.excess n) := by
  have he := common n hn E
  have hc := common n hn Eᶜ
  have hs := Stop.law_compl E
  rw [stop_total] at hs
  exact ⟨⟨sub_nonneg.mpr he.1,by linarith only [hc.1,finite_compl hn E,common_total n E]⟩,
    ⟨sub_nonneg.mpr he.2,by linarith only [hc.2,hs,common_total n E]⟩⟩

end
end P306.Revision
