import Mass
import Critical
namespace P306
open P306.Tree Finset
noncomputable section
open scoped Classical

theorem population_pos {n : ℕ} (hn : 0 < n) : 0 < ((trees n).card : ℝ) := by
  rw [card_trees _ hn]
  exact mul_pos (by norm_num) (ha.toRec.pos hn)

theorem finite_compl {n : ℕ} (hn : 0 < n) (E : Set Result) :
    finiteLaw n E + finiteLaw n Eᶜ = 1 := by
  unfold finiteLaw
  rw [← add_div, ← Nat.cast_add]
  have hc := card_filter_add_card_filter_not (s:=trees n) (fun t ↦ t.X ∈ E)
  simp only [Set.mem_compl_iff]
  rw [hc]
  exact div_self (population_pos hn).ne'

namespace Stop
theorem mass_nonneg (s : Stop) : 0 ≤ s.mass :=
  div_nonneg (pow_nonneg ratio_root.1.le _) (by norm_num)

theorem partial_le (S : Finset Stop) : ∑ s ∈ S, s.mass ≤ 1 := by
  let n := S.sup (fun s ↦ 2 * cost s.path) + 1
  have hn : 0 < n := Nat.succ_pos _
  refine (dominate n hn Set.univ S (fun s hs ↦
    ⟨Nat.lt_succ_of_le (le_sup (f:=fun u ↦ 2 * cost u.path) hs), Set.mem_univ _⟩)).trans ?_
  simpa [finiteLaw] using (div_self (population_pos hn).ne').le

theorem summable_mass : Summable mass :=
  summable_of_sum_le mass_nonneg partial_le

theorem total_le : ∑' s : Stop, s.mass ≤ 1 :=
  Real.tsum_le_of_sum_le mass_nonneg partial_le

def restrict (P : Stop → Prop) (s : Stop) := if P s then s.mass else 0

theorem rpos (P : Stop → Prop) (s : Stop) : 0 ≤ restrict P s := by
  unfold restrict
  split
  · exact mass_nonneg s
  · exact le_rfl

theorem rsum (P : Stop → Prop) : Summable (restrict P) := by
  apply summable_mass.of_nonneg_of_le (rpos P)
  intro s
  unfold restrict
  split
  · exact le_rfl
  · exact mass_nonneg s

def law (E : Set Result) := ∑' s, restrict (fun s ↦ s.seen ∈ E) s
def excess (n : ℕ) := ∑' s, restrict (fun s ↦ n ≤ 2 * cost s.path) s

theorem law_compl (E : Set Result) :
    law E + law Eᶜ = ∑' s : Stop, s.mass := by
  unfold law
  rw [← (rsum _).tsum_add (rsum _)]
  apply tsum_congr
  intro s
  simp only [restrict, Set.mem_compl_iff]
  split <;> simp_all

theorem below (n : ℕ) (hn : 0 < n) (E : Set Result) :
    law E ≤ finiteLaw n E + excess n := by
  let Q (s : Stop) := 2 * cost s.path < n ∧ s.seen ∈ E
  have small : ∑' s, restrict Q s ≤ finiteLaw n E := by
    apply Real.tsum_le_of_sum_le (rpos Q)
    intro S
    simp only [restrict, ← sum_filter]
    apply dominate n hn E
    intro s hs
    simp only [Finset.mem_filter] at hs
    exact hs.2
  refine le_trans ?_ (add_le_add_left small (excess n))
  unfold law excess
  rw [← (rsum Q).tsum_add (rsum _)]
  apply Summable.tsum_le_tsum _ (rsum _) ((rsum _).add (rsum _))
  intro s
  have := mass_nonneg s
  simp only [restrict, Q]
  split_ifs <;> grind

theorem tv (n : ℕ) (hn : 0 < n) (E : Set Result) (norm : ∑' s : Stop, s.mass = 1) :
    |finiteLaw n E - law E| ≤ excess n := by
  have h := law_compl E
  rw [norm] at h
  have f := finite_compl hn E
  have h₁ := below n hn E
  have h₂ := below n hn Eᶜ
  rw [abs_le]
  constructor <;> linarith
end Stop
end
end P306
