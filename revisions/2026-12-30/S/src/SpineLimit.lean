import SpineCaps

namespace P306.Revision.Spine
open P306.Tree Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section

def pool : Sign → ℕ → Finset Tree
  | none => trees
  | some b => roots b

theorem pool_card (i : Sign) {n : ℕ} (hn : 0 < n) :
    ((pool i n).card : ℝ) = scale i * a n := by
  cases i <;> simp [pool,scale,card_roots,card_trees n hn]

theorem pool_mem (i : Sign) (n : ℕ) (u : Tree) :
    u ∈ pool i n ↔ good i u ∧ u.count = n := by
  cases i <;> simp [good,pool,and_assoc,and_comm]

def test (n k : ℕ) (i : Sign) (A : Set Tree) :=
  (pool i n).filter (fun t => cap k t ∈ A)
def freq (n k : ℕ) (i : Sign) (A : Set Tree) : ℝ :=
  (test n k i A).card / ((pool i n).card : ℝ)

theorem freq_compl {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Sign) (A : Set Tree) :
    freq n k i A + freq n k i Aᶜ = 1 := by
  unfold freq test
  rw [← add_div,← Nat.cast_add]
  simp only [Set.mem_compl_iff]
  rw [card_filter_add_card_filter_not,pool_card i hn]
  exact div_self (mul_pos (scale_pos _) (ha.toRec.pos hn)).ne'

def remain (n k : ℕ) (s : Stop) (A : Set Tree) :=
  test (n - cost s.path) k (some s.label) (pull k s A)
def part (n k : ℕ) (s : Stop) (A : Set Tree) :=
  (remain n k s A).image (plug s.path)
theorem part_sub (n k : ℕ) (s : Stop) (A : Set Tree) : part n k s A ⊆ s.fiber n :=
  image_mono (plug s.path) (filter_subset _ _)
theorem belongs (n k : ℕ) {i : Sign} (s : Block i) (A : Set Tree)
    (h : 2 * cost s.val.path < n) : part n k s.val A ⊆ test n (k+1) i A := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
  obtain ⟨hm,hp⟩ := mem_filter.mp ht
  obtain ⟨hg,hc⟩ := (pool_mem _ _ _).mp hm
  refine mem_filter.mpr ⟨(pool_mem _ _ _).mpr ⟨good_plug s hg, by rw [count_plug]; omega⟩,?_⟩
  change cap (k+1) (plug s.val.path (cap k t)) ∈ A at hp
  rwa [one_deeper s.val (cap_idem k t)] at hp

theorem partial_bound (n k : ℕ) (i : Sign) (A : Set Tree) (F : Finset (Block i))
    (hn : 0 < n) (hF : ∀ s ∈ F, 2 * cost s.val.path < n) :
    ∑ s ∈ F, weight s *
      freq (n - cost s.val.path) k (some s.val.label) (pull k s.val A)
      ≤ freq n (k+1) i A := by
  let f := fun s : Block i => part n k s.val A
  have hsub : F.biUnion f ⊆ test n (k+1) i A :=
    biUnion_subset.mpr fun s hs => belongs n k s A (hF s hs)
  have hd : (↑F : Set (Block i)).PairwiseDisjoint f := by
    intro s hs t ht h
    exact (Stop.separate n s.val t.val (hF s hs) (hF t ht)
      (fun e => h (Subtype.ext e))).mono (part_sub _ _ _ _) (part_sub _ _ _ _)
  have hc := card_le_card hsub
  rw [card_biUnion hd] at hc
  unfold freq
  rw [pool_card i hn,le_div_iff₀ (mul_pos (scale_pos _) (ha.toRec.pos hn)),sum_mul]
  refine le_trans ?_ (Nat.cast_le.mpr hc)
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro s hs
  have H := hF s hs
  have H' : 0 < n - cost s.val.path := by omega
  have hscale := scale_pos i
  have hden := ha.toRec.pos H'
  have hratio := ha.toRec.lower (n:=n) (d:=cost s.val.path) (by omega)
  unfold f part
  rw [card_image_of_injective _ (plug_inj _),pool_card _ H',
    show scale (some s.val.label) = 1 by simp [scale],one_mul,weight,Stop.mass]
  change _ * (((remain n k s.val A).card : ℝ) / _) * _ ≤ _
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hratio
    (Nat.cast_nonneg (α:=ℝ) (remain n k s.val A).card)]

theorem fixed_depth (k : ℕ) (i : Sign) (A : Set Tree) :
    Tendsto (fun n => freq n k i A) atTop (𝓝 (μ.real (view k i ⁻¹' A))) := by
  induction k generalizing i A with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp := (mul_pos (scale_pos i) (ha.toRec.pos hn)).ne'
    have hv : view 0 i = fun _ => nil := rfl
    rw [hv,Set.preimage_const]
    by_cases h : nil ∈ A <;> simp [h,freq,test,cap,pool_card i hn,hp]
  | succ k ih =>
    have lower (B : Set Tree) (x : ℝ) (hx : x < μ.real (view (k+1) i ⁻¹' B)) :
        ∀ᶠ n in atTop, x < freq n (k+1) i B := by
      rw [event_rec] at hx
      have H := branch_mass i (B:=fun s => view k (some s.val.label) ⁻¹' pull k s.val B)
        (fun _ => view_meas _ _ _)
      obtain ⟨F,hF⟩ := (H.eventually (lt_mem_nhds hx)).exists
      let f := fun (s : Block i) (n : ℕ) =>
        weight s * freq (n - cost s.val.path) k (some s.val.label) (pull k s.val B)
      have ht : Tendsto (fun n => ∑ s ∈ F, f s n) atTop
          (𝓝 (∑ s ∈ F, weight s * μ.real (view k (some s.val.label) ⁻¹' pull k s.val B))) := by
        apply tendsto_finsetSum
        intro s _
        have hs : Tendsto (fun n : ℕ => n - cost s.val.path) atTop atTop := by
          apply tendsto_atTop.2
          intro a
          filter_upwards [eventually_ge_atTop (a + cost s.val.path)] with n hn using by omega
        exact tendsto_const_nhds.mul ((ih _ _).comp hs)
      filter_upwards [ht.eventually (lt_mem_nhds hF),
        eventually_ge_atTop (F.sup (fun s => 2 * cost s.val.path) + 1)] with n hc hn
      exact lt_of_lt_of_le hc (partial_bound n k i B F (by omega) (fun s hs =>
        Nat.lt_of_succ_le ((Nat.succ_le_succ (le_sup (f:=fun t => 2 * cost t.val.path) hs)).trans hn)))
    apply tendsto_order.mpr
    refine ⟨lower A,?_⟩
    intro x hx
    have hh : 1 - x < μ.real (view (k+1) i ⁻¹' Aᶜ) := by
      rw [Set.preimage_compl,measureReal_compl (view_meas _ _ _)]
      simp only [probReal_univ]
      linarith
    filter_upwards [lower Aᶜ _ hh,eventually_ge_atTop 1] with n h hn
    linarith only [h,freq_compl hn (k+1) i A]

theorem local_law (k : ℕ) (A : Set Tree) :
    Tendsto (fun n => capLaw n k A) atTop (𝓝 (μ.real (view k none ⁻¹' A))) :=
  fixed_depth k none A

/-- No appeal to the quantitative TV estimate. -/
theorem qualitative : Tendsto totalVariation atTop (𝓝 0) :=
  local_transfer μ (fun k => view k none) record local_law record_law
    (fun k => Filter.Eventually.of_forall (compatibility k))

end
end P306.Revision.Spine
