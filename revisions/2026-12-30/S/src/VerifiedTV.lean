import TV
import Convergence

namespace P306
open Filter Topology

theorem provedRate : TVBound := tv_rate

theorem tv_all (n : ℕ) (hn : 0 < n) :
    totalVariation n ≤ min 1 (4 /
      ((3 - 2 * Real.sqrt 2) * Real.sqrt (((n + 1) / 2 : ℕ) : ℝ))) :=
  tv_bound provedRate n hn

theorem tv_zero : Tendsto totalVariation atTop (𝓝 0) := tv_tendsto provedRate

theorem uniformly_all : TendstoUniformly finiteLaw Stop.law atTop := uniform_law provedRate

theorem tv_cutoff {ε : ℚ} (he : 0 < ε) {n : ℕ} (hn : ⌈1152 / ε^2⌉₊ ≤ n) :
    totalVariation n < (ε : ℝ) := tv_rational provedRate he hn

end P306
