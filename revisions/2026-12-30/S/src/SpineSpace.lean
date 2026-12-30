import LocalTransfer
import Cutoff
import Decorations
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Basic

namespace P306.Revision.Spine
open P306.Tree MeasureTheory Filter Topology
open scoped Classical
noncomputable section

/-- none at the top samples both signs. some b fixes the required root. -/
abbrev Sign := Option Bool
def fits (i : Sign) (b : Bool) := ∀ c, i = some c → b = c
abbrev Block (i : Sign) := {s : Stop // fits i (topLabel s.path s.label)}
def scale (i : Sign) : ℝ := if i = none then 2 else 1
def weight {i : Sign} (s : Block i) := 2 * s.val.mass / scale i
theorem scale_pos (i : Sign) : 0 < scale i := by unfold scale; split <;> norm_num
theorem weight_nn {i : Sign} (s : Block i) : 0 ≤ weight s :=
  div_nonneg (mul_nonneg (by norm_num) (Stop.mass_nonneg _)) (scale_pos i).le

theorem weights (i : Sign) : HasSum (weight (i:=i)) 1 := by
  cases i with
  | none =>
    have h : HasSum Stop.mass 1 := Stop.summable_mass.hasSum_iff.mpr stop_total
    let e : Block none ≃ Stop := ⟨Subtype.val,fun s => ⟨s,by simp [fits]⟩,
      fun _ => rfl, fun _ => rfl⟩
    apply (e.hasSum_iff.mpr h).congr_fun
    intro s
    dsimp [e, Function.comp]
    simp [weight,scale]
  | some b =>
    let e : Block (some b) ≃ S b :=
      ⟨fun s => ⟨s.val,s.property b rfl⟩,
       fun s => ⟨s.val, by simp [fits,s.property]⟩,fun _ => rfl,fun _ => rfl⟩
    apply (e.hasSum_iff.mpr (Renewal.total b)).congr_fun
    intro s
    dsimp [e, Function.comp]
    simp [weight,scale]

instance countStop : Countable Stop := by
  apply Set.countable_univ_iff.mp
  apply Stop.summable_mass.countable_support.mono
  intro s _
  exact (div_pos (pow_pos ratio_root.1 (cost s.path)) (by norm_num : (0:ℝ) < 2)).ne'

instance stopSpace : MeasurableSpace Stop := ⊤
instance stopSingleton : MeasurableSingletonClass Stop := ⟨fun _ => trivial⟩

def draw (i : Sign) : PMF (Block i) :=
  ⟨fun s => ENNReal.ofReal (weight s), by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg weight_nn (weights i).summable,
        (weights i).tsum_eq,ENNReal.ofReal_one]⟩
abbrev Seed := ∀ i : Sign, Block i
abbrev Ω := ℕ → Seed
def seed : Measure Seed := Measure.infinitePi fun i => (draw i).toMeasure
instance seedProb : IsProbabilityMeasure seed := by unfold seed; infer_instance
def μ : Measure Ω := Measure.infinitePi fun _ : ℕ => seed
instance prob : IsProbabilityMeasure μ := by unfold μ; infer_instance

def hd (i : Sign) (w : Ω) := w 0 i
def tl (w : Ω) : Ω := fun n => w (n+1)
theorem hd_meas (i : Sign) : Measurable (hd i) := by unfold hd; fun_prop
theorem tl_meas : Measurable tl := by unfold tl; fun_prop
theorem hd_map (i : Sign) : μ.map (hd i) = (draw i).toMeasure := by
  change μ.map ((fun u : Seed => u i) ∘ (fun w : Ω => w 0)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),μ,Measure.infinitePi_map_eval,
      seed,Measure.infinitePi_map_eval]

/-- A subsequence of the interlaced streams is iid. Take only entry zero
of the first stream, then all of the second. -/
def pick : ℕ → Bool × ℕ
  | 0 => (false,0)
  | n+1 => (true,n)
def join (u : Bool → Ω) : Ω := fun j => u (pick j).1 (pick j).2
theorem join_meas : Measurable join := by unfold join; fun_prop
theorem joined : (Measure.infinitePi (fun _ : Bool => μ)).map join = μ := by
  have hi : Function.Injective pick := by
    intro n m h
    cases n <;> cases m <;> simp_all [pick]
  let c := (MeasurableEquiv.curry Bool ℕ Seed).symm
  let f := fun v : Bool × ℕ → Seed => fun j => v (pick j)
  change Measure.map (f ∘ c) _ = _
  rw [← Measure.map_map (by unfold f; fun_prop) c.measurable]
  have hc : (Measure.infinitePi (fun _ : Bool => μ)).map c =
      Measure.infinitePi (fun _ : Bool × ℕ => seed) :=
    Measure.infinitePi_map_curry_symm (fun (_ : Bool) (_ : ℕ) => seed)
  rw [hc]
  exact Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : Bool × ℕ => seed) hi

theorem head_tail (i : Sign) (s : Block i) {B : Set Ω} (hB : MeasurableSet B) :
    μ.real {w | hd i w = s ∧ tl w ∈ B} = weight s * μ.real B := by
  let A := hd i ⁻¹' {s}
  have hA : MeasurableSet A := hd_meas i (measurableSet_singleton _)
  have h₁ : μ.real A = weight s := by
    unfold A Measure.real
    rw [← Measure.map_apply (hd_meas i) (measurableSet_singleton _),hd_map,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (weight_nn _)
  have h₂ : MeasurableSet {w | hd i w = s ∧ tl w ∈ B} := hA.inter (tl_meas hB)
  let ν := Measure.infinitePi (fun _ : Bool => μ)
  let g := fun u : Bool → Ω => (u false,u true)
  have hg : ν.map g = μ.prod μ :=
    Measure.infinitePi_map_eval_prod (P:=fun _ : Bool => μ) (by decide : false ≠ true)
  rw [← h₁, ← measureReal_prod_prod, ← hg]
  unfold Measure.real
  rw [Measure.map_apply (by unfold g; fun_prop) (hA.prod hB)]
  exact (congrArg ENNReal.toReal ((congrArg (fun m : Measure Ω =>
      m {w | hd i w = s ∧ tl w ∈ B}) joined.symm).trans
        (Measure.map_apply join_meas h₂)))

def branch (i : Sign) (B : Block i → Set Ω) := {w : Ω | tl w ∈ B (hd i w)}
theorem split_set (i : Sign) (B : Block i → Set Ω) :
    branch i B = ⋃ s : Block i, {w | hd i w = s ∧ tl w ∈ B s} := by
  ext w
  simp [branch]
theorem branch_meas (i : Sign) {B : Block i → Set Ω} (hm : ∀ s, MeasurableSet (B s)) :
    MeasurableSet (branch i B) := by
  rw [split_set]
  exact MeasurableSet.iUnion fun s =>
    (hd_meas i (measurableSet_singleton s)).inter (tl_meas (hm s))
theorem branch_mass (i : Sign) {B : Block i → Set Ω} (hm : ∀ s, MeasurableSet (B s)) :
    HasSum (fun s => weight s * μ.real (B s)) (μ.real (branch i B)) := by
  have hs : Summable (fun s => weight s * μ.real (B s)) := by
    apply Summable.of_nonneg_of_le (fun s => mul_nonneg (weight_nn s) measureReal_nonneg)
      _ (weights i).summable
    intro s
    exact mul_le_of_le_one_right (weight_nn _) (by simp)
  apply hs.hasSum_iff.mpr
  rw [split_set,Measure.real,measure_iUnion,ENNReal.tsum_toReal_eq]
  · exact tsum_congr fun s => (head_tail i s (hm s)).symm
  · exact fun _ => measure_ne_top _ _
  · intro s t h
    exact Set.disjoint_left.mpr fun w hw hw' => h (hw.1.symm.trans hw'.1)
  · exact fun s => (hd_meas i (measurableSet_singleton s)).inter (tl_meas (hm s))

end
end P306.Revision.Spine
