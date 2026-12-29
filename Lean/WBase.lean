import W
import QueryEval

namespace P306.Query

theorem W_base :
    (W true free, W false free) = Q2.pairVal base.1 := by
  simp [W_free_true, W_free_false, Q2.pairVal, base, Q2.tau_val, Q2.chainMass_val, Q2.rho_val]

theorem W_signed (b : Bool) : W b free = Q2.val (signed base b).1 := by
  cases b
  · exact congrArg Prod.snd W_base
  · exact congrArg Prod.fst W_base

theorem saturated_chain (h : ℕ) :
    HasSum (fun k : ℕ => (3 - 2 * Real.sqrt 2)^(h+k)) (Q2.val (chainWeight h h)) := by
  have H := (hasSum_geometric_of_lt_one ratio_root.1.le
    (show 3 - 2 * Real.sqrt 2 < 1 by linarith [ratio_root.2.1])).mul_left
    ((3 - 2 * Real.sqrt 2)^h)
  simpa [chainWeight, Q2.rho_val, div_eq_mul_inv, pow_add] using H

end P306.Query
