import QueryFull
import WBase
import Joint

namespace P306.Query
noncomputable section
open scoped Classical

def V (b : Bool) (q : request) : ℝ :=
  2 * ∑' t : Stop, Stop.restrict (fun t ↦ topLabel t.path t.label = b ∧ accepts q t.seen) t

def masses (q : request) : solution ℝ := ((W true q, W false q), (V true q, V false q))

theorem signed_masses (q : request) (b : Bool) : signed (masses q) b = (W b q, V b q) := by
  cases b <;> rfl

theorem initial_masses (hv : ∀ b, V b free = 1) : masses free = Q2.dualVal base := by
  apply Prod.ext
  · exact W_base
  · simp [masses, Q2.dualVal, base, Q2.pairVal, hv]

def event (q : request) : Set Result := {x | accepts q x}

theorem atom_event (x : Result) : event (atom x) = {x} :=
  Set.ext fun _ ↦ accepts_atom _ _

theorem mass_law (q : request) : eventMass masses q = Stop.law (event q) := by
  unfold eventMass masses V
  dsimp only
  rw [← mul_add, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [← (Stop.rsum _).tsum_add (Stop.rsum _)]
  apply tsum_congr
  intro t
  cases he : topLabel t.path t.label <;> by_cases ha : accepts q t.seen <;>
    simp [Stop.restrict, event, he, ha]

theorem mass_range (q : request) : 0 ≤ eventMass masses q ∧ eventMass masses q ≤ 1 := by
  rw [mass_law]
  have e := Stop.law_compl (event q)
  rw [stop_total] at e
  exact ⟨nonnegative_law _, by linarith only [e, nonnegative_law (event q)ᶜ]⟩

theorem exact_law (hz : Recursions masses) (q : request) :
    Stop.law (event q) = (probability q).val :=
  (mass_law q).symm.trans (probability_val hz q).symm

theorem certified_law (hz : Recursions masses) (q : request) (ε : ℚ) (hε : 0 < ε) :
    encloses (Stop.law (event q)) (interval q ε) ∧
    (interval q ε).2 - (interval q ε).1 < ε := by
  rw [← mass_law]
  exact interval_spec hz q (mass_range q).1 (mass_range q).2 ε hε

theorem certified_atom (hz : Recursions masses) (x : Result) (ε : ℚ) (hε : 0 < ε) :
    let I := interval (atom x) ε
    0 ≤ I.1 ∧ (I.1 : ℝ) ≤ Stop.law {x} ∧ Stop.law {x} ≤ (I.2 : ℝ) ∧
      I.2 ≤ 1 ∧ I.2 - I.1 < ε := by
  obtain ⟨he, hw⟩ := certified_law hz (atom x) ε hε
  rw [atom_event] at he
  exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2,hw⟩

end
end P306.Query
