import Tail
import Limit

namespace P306
open Finset
open scoped Classical

/-- Any uniform finite bound on one event passes to the stopped subprobability.
Every finite family of stops is simultaneously valid for one sufficiently large n. -/
theorem Stop.law_uniform_bound (E : Set Result) (c : ℝ)
    (h : ∀ n, 0 < n → finiteLaw n E ≤ c) : Stop.law E ≤ c := by
  apply Real.tsum_le_of_sum_le (Stop.rpos _)
  intro S
  let n := S.sup (fun s => 2 * cost s.path) + 1
  have hn : 0 < n := Nat.succ_pos _
  simp only [Stop.restrict, ← sum_filter]
  refine (Stop.dominate n hn E _ ?_).trans (h n hn)
  intro s hs
  obtain ⟨hs,hE⟩ := mem_filter.mp hs
  exact ⟨Nat.lt_succ_of_le (le_sup (f := fun u => 2 * cost u.path) hs), hE⟩

theorem finiteLaw_le_one (n : ℕ) (hn : 0 < n) (E : Set Result) : finiteLaw n E ≤ 1 := by
  unfold finiteLaw
  rw [div_le_iff₀ (population_pos hn), one_mul]
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem finite_tail_min (n h : ℕ) (hn : 0 < n) :
    finiteLaw n {x | ∃ i : Fin 8, h ≤ x i} ≤ min 1 (5 / 2^h) := by
  exact le_min (finiteLaw_le_one n hn _) (finite_tail n h hn)

theorem Stop.law_tail (h : ℕ) :
    Stop.law {x | ∃ i : Fin 8, h ≤ x i} ≤ min 1 (5 / 2^h) :=
  Stop.law_uniform_bound _ _ (fun n => finite_tail_min n h)

theorem joint_tail (n h : ℕ) (hn : 0 < n) :
    max (finiteLaw n {x | ∃ i : Fin 8, h ≤ x i})
        (Stop.law {x | ∃ i : Fin 8, h ≤ x i}) ≤ min 1 (5 / 2^h) :=
  max_le (finite_tail_min n h hn) (Stop.law_tail h)
end P306
