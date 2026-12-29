import VStep
import QueryBridge
import QueryChains

/-! The joint limit on signed binary trees, with exact and interval queries. -/
namespace P306
open Filter Topology
open scoped Classical
namespace Query
theorem actual_recursions : Recursions masses :=
  mass_recursions (fun q hq b ↦ W_fullSum (z:=masses) (fun _ ↦ rfl) hq (chainFormula_all q) b)
    V_fullSum

theorem exact_query (q : request) :
    Stop.law (event q) = (probability q).val := exact_law actual_recursions q

theorem exact_atom (x : Result) :
    Stop.law {x} = (probability (atom x)).val := by
  rw [← atom_event]
  exact exact_query _

theorem atom_certificate (x : Result) (ε : ℚ) (hε : 0 < ε) :
    let I := interval (atom x) ε
    0 ≤ I.1 ∧ (I.1 : ℝ) ≤ Stop.law {x} ∧ Stop.law {x} ≤ (I.2 : ℝ) ∧
      I.2 ≤ 1 ∧ I.2 - I.1 < ε := certified_atom actual_recursions x ε hε
end Query

def JointClaim : Prop :=
  (∀ E, 0 ≤ Stop.law E) ∧ HasSum (fun x : Result ↦ Stop.law {x}) 1 ∧
  (∀ E : Set Result, HasSum (fun x : Result ↦ if x ∈ E then Stop.law {x} else 0) (Stop.law E)) ∧
  Tendsto totalVariation atTop (𝓝 0) ∧
  (∀ n : ℕ, 0 < n → totalVariation n ≤ min 1 (4 /
    ((3 - 2 * Real.sqrt 2) * Real.sqrt (((n + 1) / 2 : ℕ) : ℝ)))) ∧
  (∀ n h : ℕ, 0 < n → max (finiteLaw n {x | ∃ i : Fin 8, h ≤ x i})
        (Stop.law {x | ∃ i : Fin 8, h ≤ x i}) ≤ min 1 (5 / 2^h)) ∧
  (∀ (ε : ℚ), 0 < ε → ∀ n : ℕ, ⌈1152 / ε^2⌉₊ ≤ n → totalVariation n < (ε : ℝ)) ∧
  (∀ q, Stop.law (Query.event q) = (Query.probability q).val) ∧
  (∀ (q : Query.request) (ε : ℚ), 0 < ε →
    encloses (Stop.law (Query.event q)) (Query.interval q ε) ∧
    (Query.interval q ε).2 - (Query.interval q ε).1 < ε) ∧
  (∀ (x : Result) (ε : ℚ), 0 < ε → let I := Query.interval (Query.atom x) ε
    0 ≤ I.1 ∧ (I.1 : ℝ) ≤ Stop.law {x} ∧ Stop.law {x} ≤ (I.2 : ℝ) ∧
      I.2 ≤ 1 ∧ I.2 - I.1 < ε)

theorem joint_limit : JointClaim :=
  ⟨nonnegative_law, atom_total, event_sum, tv_zero, tv_all, joint_tail,
    fun _ he _ hn ↦ tv_cutoff he hn, Query.exact_query,
    Query.certified_law Query.actual_recursions, Query.atom_certificate⟩
end P306
