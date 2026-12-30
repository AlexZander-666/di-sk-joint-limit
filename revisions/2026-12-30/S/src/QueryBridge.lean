import QueryRows
import QueryLaw
import Renewal

namespace P306.Query

theorem V_eq (b : Bool) (q : request) : V b q = Renewal.V b (event q) :=
  Renewal.restrict_eq b (event q)

theorem V_free (b : Bool) : V b free = 1 := by
  have e : event free = Set.univ := Set.eq_univ_of_forall accepts_free
  rw [V_eq, e, Renewal.V_univ]

theorem mass_recursions
    (hw : ∀ q, q ≠ free → ∀ s, W s q = (fullSum masses q s).1)
    (hv : ∀ q, q ≠ free → ∀ s, V s q = (fullSum masses q s).2) :
    Recursions masses := by
  apply rows_to_recursions _ (initial_masses V_free)
  intro q hne s
  rw [signed_masses]
  exact Prod.ext (hw q hne s) (hv q hne s)

end P306.Query
