import QuerySpec

namespace P306.Query
open Q2

def chainVector (i j : ℕ) : vector :=
  fun k ↦ match k.val with
  | 2 => i
  | 3 => j
  | 4 | 5 => i+j
  | _ => 0

noncomputable def fullTerm (z : request → solution ℝ) (q : request) (s : Bool)
    (u : Kind × Kind) : ℝ × ℝ :=
  let p := planOf s u.1 u.2
  if enabled p q then
    product rho.val (weight val z (height q) (child p q false) u.1)
      (weight val z (height q) (child p q true) u.2)
  else (0,0)

noncomputable def fullSum (z : request → solution ℝ) (q : request) (s : Bool) : ℝ × ℝ :=
  (if s then (0,0) else ((twoChains q).val,0)) +
    ∑ u ∈ (branches s (height q)).toFinset, fullTerm z q s u

end P306.Query
