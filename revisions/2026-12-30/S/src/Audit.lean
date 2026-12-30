import Theorem
open P306 Filter Topology
open scoped Classical
namespace Receipt
abbrev outcome := Fin 8 → ℕ
abbrev obs := Fin 8 → Option ℕ
abbrev hit (k : ℕ) : Set outcome := {a | ∃ j : Fin 8, a j ≥ k}
example :
  (∀ A : Set outcome, 0 ≤ Stop.law A) ∧
  HasSum (fun a : outcome => Stop.law {a}) 1 ∧
  (∀ A : Set outcome, HasSum (fun a => if a ∈ A then Stop.law {a} else 0) (Stop.law A)) ∧
  Tendsto (fun n => ⨆ A : Set outcome, |finiteLaw n A - Stop.law A|) atTop (𝓝 0) ∧
  (∀ n : ℕ, n > 0 → totalVariation n ≤ min 1 (4 / ((3 - 2 * Real.sqrt 2) *
    Real.sqrt (↑((n+1)/2 : ℕ) : ℝ)))) ∧
  (∀ n k : ℕ, n > 0 → max (finiteLaw n (hit k)) (Stop.law (hit k)) ≤ min 1 (5 / 2^k)) ∧
  (∀ δ : ℚ, δ > 0 → ∀ n : ℕ, n ≥ ⌈1152 / δ^2⌉₊ → totalVariation n < (δ : ℝ)) ∧
  (∀ q : obs, Stop.law {a | Query.accepts q a} = (Query.probability q).val) ∧
  (∀ (q : obs) (δ : ℚ), δ > 0 →
    encloses (Stop.law {a | Query.accepts q a}) (Query.interval q δ) ∧
    (Query.interval q δ).2 - (Query.interval q δ).1 < δ) ∧
  (∀ (a : outcome) (δ : ℚ), δ > 0 →
    let pair := Query.interval (fun j => some (a j)) δ
    0 ≤ pair.1 ∧ (pair.1 : ℝ) ≤ Stop.law {a} ∧ Stop.law {a} ≤ (pair.2 : ℝ) ∧
    pair.2 ≤ 1 ∧ pair.2 - pair.1 < δ) := P306.joint_limit
example (n : ℕ) (A : Set outcome) :
  finiteLaw n A = (((trees n).filter (fun t => t.X ∈ A)).card : ℝ) / (trees n).card := rfl
example (q : obs) : Stop.law {a | Query.accepts q a} = (Query.probability q).val :=
  Query.exact_query q
example (a : outcome) : Stop.law {a} = (Query.probability (fun j => some (a j))).val :=
  Query.exact_atom a
end Receipt

#print P306.JointClaim
example : P306.JointClaim := P306.joint_limit
#check P306.joint_limit
#print axioms P306.joint_limit
#check P306.Query.actual_recursions
#print axioms P306.Query.actual_recursions
#check P306.Query.exact_query
#print axioms P306.Query.exact_query
#check P306.Query.exact_atom
#print axioms P306.Query.exact_atom
#check P306.Query.atom_certificate
#print axioms P306.Query.atom_certificate
#check P306.Query.V_fullSum
#print axioms P306.Query.V_fullSum
#check P306.Query.move_transfer
#print axioms P306.Query.move_transfer
#check P306.Query.vstep_sum
#print axioms P306.Query.vstep_sum
#check P306.Query.node_transfer
#print axioms P306.Query.node_transfer
#check P306.atom_total
#print axioms P306.atom_total
#check P306.event_sum
#print axioms P306.event_sum
#check P306.Tree.legal
#print axioms P306.Tree.legal
#check P306.Tree.count
#print axioms P306.Tree.count
#check P306.Tree.X
#print axioms P306.Tree.X
#check P306.Tree.bfs
#print axioms P306.Tree.bfs
#check P306.Tree.levels
#print axioms P306.Tree.levels
#check P306.finiteLaw
#print axioms P306.finiteLaw
#check P306.Stop.law
#print axioms P306.Stop.law
#check P306.totalVariation
#print axioms P306.totalVariation
#check P306.Query.chainFormula_all
#print axioms P306.Query.chainFormula_all
#check P306.joint_tail
#print axioms P306.joint_tail
#check P306.stop_total
#print axioms P306.stop_total
#check P306.tv_all
#print axioms P306.tv_all
#check P306.tv_zero
#print axioms P306.tv_zero
#check P306.tv_cutoff
#print axioms P306.tv_cutoff
#check P306.normalized_law
#print axioms P306.normalized_law
#check P306.nonnegative_law
#print axioms P306.nonnegative_law
#check P306.Query.W_fullSum
#print axioms P306.Query.W_fullSum
#check P306.certDen
#print axioms P306.certDen
#check P306.certRoot
#print axioms P306.certRoot
#check P306.certDen_pos
#print axioms P306.certDen_pos
#check P306.certDen_width
#print axioms P306.certDen_width
#check P306.certRoot_spec
#print axioms P306.certRoot_spec
#check P306.rootLo
#print axioms P306.rootLo
#check P306.rootHi
#print axioms P306.rootHi
#check P306.rootBounds
#print axioms P306.rootBounds
#check P306.rawBounds
#print axioms P306.rawBounds
#check P306.rawBounds_spec
#print axioms P306.rawBounds_spec
#check P306.clipBounds
#print axioms P306.clipBounds
#check P306.encloses
#print axioms P306.encloses
#check P306.clipBounds_spec
#print axioms P306.clipBounds_spec
#check P306.atomBounds
#print axioms P306.atomBounds
#check P306.atomBounds_spec
#print axioms P306.atomBounds_spec
#check P306.atomBounds_zero
#print axioms P306.atomBounds_zero
#check P306.widenBounds
#print axioms P306.widenBounds
#check P306.widenBounds_spec
#print axioms P306.widenBounds_spec
#check P306.Q2
#print axioms P306.Q2
#check P306.Q2.norm
#print axioms P306.Q2.norm
#check P306.Q2.conj
#print axioms P306.Q2.conj
#check P306.Q2.recip
#print axioms P306.Q2.recip
#check P306.Q2.pow
#print axioms P306.Q2.pow
#check P306.Q2.val
#print axioms P306.Q2.val
#check P306.Q2.val_zero
#print axioms P306.Q2.val_zero
#check P306.Q2.val_one
#print axioms P306.Q2.val_one
#check P306.Q2.val_add
#print axioms P306.Q2.val_add
#check P306.Q2.val_sub
#print axioms P306.Q2.val_sub
#check P306.Q2.val_mul
#print axioms P306.Q2.val_mul
#check P306.Q2.val_pow
#print axioms P306.Q2.val_pow
#check P306.Q2.val_zero_iff
#print axioms P306.Q2.val_zero_iff
#check P306.Q2.val_injective
#print axioms P306.Q2.val_injective
#check P306.Q2.norm_val
#print axioms P306.Q2.norm_val
#check P306.Q2.norm_ne
#print axioms P306.Q2.norm_ne
#check P306.Q2.val_recip
#print axioms P306.Q2.val_recip
#check P306.Q2.val_div
#print axioms P306.Q2.val_div
#check P306.Q2.rho
#print axioms P306.Q2.rho
#check P306.Q2.tau
#print axioms P306.Q2.tau
#check P306.Q2.chainMass
#print axioms P306.Q2.chainMass
#check P306.Q2.rho_val
#print axioms P306.Q2.rho_val
#check P306.Q2.tau_val
#print axioms P306.Q2.tau_val
#check P306.Q2.chainMass_val
#print axioms P306.Q2.chainMass_val
#check P306.Q2.pairVal
#print axioms P306.Q2.pairVal
#check P306.Q2.dualVal
#print axioms P306.Q2.dualVal
#check P306.Q2.det_val
#print axioms P306.Q2.det_val
#check P306.Q2.det_norm_ne
#print axioms P306.Q2.det_norm_ne
#check P306.Q2.solve_val
#print axioms P306.Q2.solve_val
#check P306.Q2.augment_val
#print axioms P306.Q2.augment_val
#check P306.Q2.solveDual_val
#print axioms P306.Q2.solveDual_val
#check P306.Q2.average
#print axioms P306.Q2.average
#check P306.Q2.average_val
#print axioms P306.Q2.average_val
#check P306.Q2.rowProb
#print axioms P306.Q2.rowProb
#check P306.Q2.bounds
#print axioms P306.Q2.bounds
#check P306.Q2.bounds_spec
#print axioms P306.Q2.bounds_spec
#check P306.Q2.rowProb_val
#print axioms P306.Q2.rowProb_val
#check P306.Q2.rowProb_bounds
#print axioms P306.Q2.rowProb_bounds
#check P306.RowKernel
#print axioms P306.RowKernel
#check P306.RowKernel.map
#print axioms P306.RowKernel.map
#check P306.RowKernel.det
#print axioms P306.RowKernel.det
#check P306.RowKernel.residual
#print axioms P306.RowKernel.residual
#check P306.RowKernel.solve
#print axioms P306.RowKernel.solve
#check P306.RowKernel.augment
#print axioms P306.RowKernel.augment
#check P306.RowKernel.solveDual
#print axioms P306.RowKernel.solveDual
#check P306.RowKernel.Gap
#print axioms P306.RowKernel.Gap
#check P306.RowKernel.det_pos
#print axioms P306.RowKernel.det_pos
#check P306.RowKernel.residual_solve
#print axioms P306.RowKernel.residual_solve
#check P306.RowKernel.solve_residual
#print axioms P306.RowKernel.solve_residual
#check P306.RowKernel.residual_iff
#print axioms P306.RowKernel.residual_iff
#check P306.RowKernel.residual_bijective
#print axioms P306.RowKernel.residual_bijective
#check P306.RowKernel.DualEq
#print axioms P306.RowKernel.DualEq
#check P306.RowKernel.dual_iff
#print axioms P306.RowKernel.dual_iff
#check P306.RowKernel.dual_unique
#print axioms P306.RowKernel.dual_unique
#check P306.RowKernel.fixed_iff
#print axioms P306.RowKernel.fixed_iff
#check P306.RowKernel.dual_fixed_iff
#print axioms P306.RowKernel.dual_fixed_iff
#check P306.Query.request
#print axioms P306.Query.request
#check P306.Query.vector
#print axioms P306.Query.vector
#check P306.Query.free
#print axioms P306.Query.free
#check P306.Query.atom
#print axioms P306.Query.atom
#check P306.Query.accepts
#print axioms P306.Query.accepts
#check P306.Query.accepts_atom
#print axioms P306.Query.accepts_atom
#check P306.Query.accepts_free
#print axioms P306.Query.accepts_free
#check P306.Query.cost
#print axioms P306.Query.cost
#check P306.Query.rank
#print axioms P306.Query.rank
#check P306.Query.height
#print axioms P306.Query.height
#check P306.Query.cost_inj
#print axioms P306.Query.cost_inj
#check P306.Query.rank_zero
#print axioms P306.Query.rank_zero
#check P306.Query.lt_height
#print axioms P306.Query.lt_height
#check P306.Query.Projection
#print axioms P306.Query.Projection
#check P306.Query.Projection.read
#print axioms P306.Query.Projection.read
#check P306.Query.Projection.valid
#print axioms P306.Query.Projection.valid
#check P306.Query.Projection.pass
#print axioms P306.Query.Projection.pass
#check P306.Query.Projection.transfer
#print axioms P306.Query.Projection.transfer
#check P306.Query.Projection.pass_le
#print axioms P306.Query.Projection.pass_le
#check P306.Query.Projection.pass_exclusive
#print axioms P306.Query.Projection.pass_exclusive
#check P306.Query.Projection.pass_same
#print axioms P306.Query.Projection.pass_same
#check P306.Query.plan
#print axioms P306.Query.plan
#check P306.Query.child
#print axioms P306.Query.child
#check P306.Query.enabled
#print axioms P306.Query.enabled
#check P306.Query.assemble
#print axioms P306.Query.assemble
#check P306.Query.joint_transfer
#print axioms P306.Query.joint_transfer
#check P306.Query.child_le
#print axioms P306.Query.child_le
#check P306.Query.child_height
#print axioms P306.Query.child_height
#check P306.Query.child_rank_iff
#print axioms P306.Query.child_rank_iff
#check P306.Query.child_lt
#print axioms P306.Query.child_lt
#check P306.Query.sibling_free
#print axioms P306.Query.sibling_free
#check P306.Query.same_iff
#print axioms P306.Query.same_iff
#check P306.Query.Below
#print axioms P306.Query.Below
#check P306.Query.child_below
#print axioms P306.Query.child_below
#check P306.Query.below_card
#print axioms P306.Query.below_card
#check P306.Query.Kind
#print axioms P306.Query.Kind
#check P306.Query.Kind.root
#print axioms P306.Query.Kind.root
#check P306.Query.Projection.shift
#print axioms P306.Query.Projection.shift
#check P306.Query.Kind.prepend
#print axioms P306.Query.Kind.prepend
#check P306.Query.rootStep
#print axioms P306.Query.rootStep
#check P306.Query.planOf
#print axioms P306.Query.planOf
#check P306.Query.markedPlan
#print axioms P306.Query.markedPlan
#check P306.Query.shift_zero_ask
#print axioms P306.Query.shift_zero_ask
#check P306.Query.root_ne
#print axioms P306.Query.root_ne
#check P306.Query.from_left
#print axioms P306.Query.from_left
#check P306.Query.from_right
#print axioms P306.Query.from_right
#check P306.Query.allowed
#print axioms P306.Query.allowed
#check P306.Query.gate
#print axioms P306.Query.gate
#check P306.Query.prepend_mixed
#print axioms P306.Query.prepend_mixed
#check P306.Query.marked_iff
#print axioms P306.Query.marked_iff
#check P306.Query.gate_iff
#print axioms P306.Query.gate_iff
#check P306.Query.gate_weaken
#print axioms P306.Query.gate_weaken
#check P306.Query.no_both
#print axioms P306.Query.no_both
#check P306.Query.siblingTotal
#print axioms P306.Query.siblingTotal
#check P306.Query.siblingMarked
#print axioms P306.Query.siblingMarked
#check P306.Query.straight
#print axioms P306.Query.straight
#check P306.Query.straightMarked
#print axioms P306.Query.straightMarked
#check P306.Query.signs
#print axioms P306.Query.signs
#check P306.Query.K₀
#print axioms P306.Query.K₀
#check P306.Query.K₁
#print axioms P306.Query.K₁
#check P306.Query.rho_pos
#print axioms P306.Query.rho_pos
#check P306.Query.tau_lower
#print axioms P306.Query.tau_lower
#check P306.Query.normalized
#print axioms P306.Query.normalized
#check P306.Query.straight_bounds
#print axioms P306.Query.straight_bounds
#check P306.Query.straight_blocked
#print axioms P306.Query.straight_blocked
#check P306.Query.straight_sum
#print axioms P306.Query.straight_sum
#check P306.Query.kernel_gap
#print axioms P306.Query.kernel_gap
#check P306.Query.kernel_det_norm
#print axioms P306.Query.kernel_det_norm
#check P306.Query.solution
#print axioms P306.Query.solution
#check P306.Query.base
#print axioms P306.Query.base
#check P306.Query.geom
#print axioms P306.Query.geom
#check P306.Query.zeroOK
#print axioms P306.Query.zeroOK
#check P306.Query.twoChains
#print axioms P306.Query.twoChains
#check P306.Query.chainWeight
#print axioms P306.Query.chainWeight
#check P306.Query.chains
#print axioms P306.Query.chains
#check P306.Query.branches
#print axioms P306.Query.branches
#check P306.Query.branches_length
#print axioms P306.Query.branches_length
#check P306.Query.signed
#print axioms P306.Query.signed
#check P306.Query.weight
#print axioms P306.Query.weight
#check P306.Query.product
#print axioms P306.Query.product
#check P306.Query.lowerTerm
#print axioms P306.Query.lowerTerm
#check P306.Query.addMass
#print axioms P306.Query.addMass
#check P306.Query.lowerSum
#print axioms P306.Query.lowerSum
#check P306.Query.rhs
#print axioms P306.Query.rhs
#check P306.Query.solveAt
#print axioms P306.Query.solveAt
#check P306.Query.evalFuel
#print axioms P306.Query.evalFuel
#check P306.Query.evaluate
#print axioms P306.Query.evaluate
#check P306.Query.probability
#print axioms P306.Query.probability
#check P306.Query.interval
#print axioms P306.Query.interval
#check P306.Query.Recursions
#print axioms P306.Query.Recursions
#check P306.Query.weight_val
#print axioms P306.Query.weight_val
#check P306.Query.product_val
#print axioms P306.Query.product_val
#check P306.Query.lowerTerm_val
#print axioms P306.Query.lowerTerm_val
#check P306.Query.addMass_val
#print axioms P306.Query.addMass_val
#check P306.Query.lowerSum_val
#print axioms P306.Query.lowerSum_val
#check P306.Query.rhs_val
#print axioms P306.Query.rhs_val
#check P306.Query.solveAt_val
#print axioms P306.Query.solveAt_val
#check P306.Query.evalFuel_val
#print axioms P306.Query.evalFuel_val
#check P306.Query.evaluate_val
#print axioms P306.Query.evaluate_val
#check P306.Query.unique
#print axioms P306.Query.unique
#check P306.Query.eventMass
#print axioms P306.Query.eventMass
#check P306.Query.probability_val
#print axioms P306.Query.probability_val
#check P306.Query.interval_spec
#print axioms P306.Query.interval_spec
#check P306.Query.chainVector
#print axioms P306.Query.chainVector
#check P306.Query.fullTerm
#print axioms P306.Query.fullTerm
#check P306.Query.fullSum
#print axioms P306.Query.fullSum
#check P306.Query.V
#print axioms P306.Query.V
#check P306.Query.masses
#print axioms P306.Query.masses
#check P306.Query.signed_masses
#print axioms P306.Query.signed_masses
#check P306.Query.initial_masses
#print axioms P306.Query.initial_masses
#check P306.Query.event
#print axioms P306.Query.event
#check P306.Query.atom_event
#print axioms P306.Query.atom_event
#check P306.Query.mass_law
#print axioms P306.Query.mass_law
#check P306.Query.mass_range
#print axioms P306.Query.mass_range
#check P306.Query.exact_law
#print axioms P306.Query.exact_law
#check P306.Query.certified_law
#print axioms P306.Query.certified_law
#check P306.Query.certified_atom
#print axioms P306.Query.certified_atom
#check P306.Query.mass
#print axioms P306.Query.mass
#check P306.Query.rights
#print axioms P306.Query.rights
#check P306.Query.lefts
#print axioms P306.Query.lefts
#check P306.Query.keep
#print axioms P306.Query.keep
#check P306.Query.kept
#print axioms P306.Query.kept
#check P306.Query.rho_lt_one
#print axioms P306.Query.rho_lt_one
#check P306.Query.height_pos
#print axioms P306.Query.height_pos
#check P306.Query.chain_total
#print axioms P306.Query.chain_total
#check P306.Query.keep_chains
#print axioms P306.Query.keep_chains
#check P306.Query.keep_mixed
#print axioms P306.Query.keep_mixed
#check P306.Query.keep_empty
#print axioms P306.Query.keep_empty
#check P306.Query.keep_lefts
#print axioms P306.Query.keep_lefts
#check P306.Query.keep_rights
#print axioms P306.Query.keep_rights
#check P306.Query.side
#print axioms P306.Query.side
#check P306.Query.no_chain_ask
#print axioms P306.Query.no_chain_ask
#check P306.Query.same_mixed
#print axioms P306.Query.same_mixed
#check P306.Query.sameTerm
#print axioms P306.Query.sameTerm
#check P306.Query.product_comm
#print axioms P306.Query.product_comm
#check P306.Query.sameTerm_eq
#print axioms P306.Query.sameTerm_eq
#check P306.Query.split_term
#print axioms P306.Query.split_term
#check P306.Query.branches_layout
#print axioms P306.Query.branches_layout
#check P306.Query.chains_nodup
#print axioms P306.Query.chains_nodup
#check P306.Query.mixed_not_mem_chains
#print axioms P306.Query.mixed_not_mem_chains
#check P306.Query.rights_nodup
#print axioms P306.Query.rights_nodup
#check P306.Query.branches_nodup
#print axioms P306.Query.branches_nodup
#check P306.Query.prod_sum
#print axioms P306.Query.prod_sum
#check P306.Query.left_sum
#print axioms P306.Query.left_sum
#check P306.Query.right_piece
#print axioms P306.Query.right_piece
#check P306.Query.right_sum
#print axioms P306.Query.right_sum
#check P306.Query.lower_sum_eq
#print axioms P306.Query.lower_sum_eq
#check P306.Query.full_sum_eq
#print axioms P306.Query.full_sum_eq
#check P306.Query.rows_to_recursions
#print axioms P306.Query.rows_to_recursions
#check P306.Query.V_eq
#print axioms P306.Query.V_eq
#check P306.Query.V_free
#print axioms P306.Query.V_free
#check P306.Query.mass_recursions
#print axioms P306.Query.mass_recursions
#check P306.Query.chainFits
#print axioms P306.Query.chainFits
#check P306.Query.chainZeros
#print axioms P306.Query.chainZeros
#check P306.Query.chain_iff
#print axioms P306.Query.chain_iff
#check P306.Query.geom_sum
#print axioms P306.Query.geom_sum
#check P306.Query.free_chains_sum
#print axioms P306.Query.free_chains_sum
#check P306.Query.chainWays
#print axioms P306.Query.chainWays
#check P306.Query.fixed_chains_sum
#print axioms P306.Query.fixed_chains_sum
#check P306.CountConv.nonneg
#print axioms P306.CountConv.nonneg
#check P306.CountConv.residual
#print axioms P306.CountConv.residual
#check P306.CountConv.weighted
#print axioms P306.CountConv.weighted
#check P306.CountConv.critical_partial
#print axioms P306.CountConv.critical_partial
#check P306.CountConv.critical_summable
#print axioms P306.CountConv.critical_summable
#check P306.CountConv.critical_tsum
#print axioms P306.CountConv.critical_tsum
#check P306.ratio_normalize
#print axioms P306.ratio_normalize
#check P306.CountConv.gas_summable
#print axioms P306.CountConv.gas_summable
#check P306.CountConv.gas_tsum_le
#print axioms P306.CountConv.gas_tsum_le
#check P306.CountConv.eval_fixed
#print axioms P306.CountConv.eval_fixed
#check P306.CountConv.gas_le_one
#print axioms P306.CountConv.gas_le_one
#check P306.CountConv.gas_eq
#print axioms P306.CountConv.gas_eq
#check P306.CountConv.gas_bound
#print axioms P306.CountConv.gas_bound
#check P306.half_le_one_sub_pow
#print axioms P306.half_le_one_sub_pow
#check P306.CountConv.gas_tail
#print axioms P306.CountConv.gas_tail
#check P306.ratio_root
#print axioms P306.ratio_root
#check P306.CountRec.bounds
#print axioms P306.CountRec.bounds
#check P306.CountRec.pos
#print axioms P306.CountRec.pos
#check P306.CountRec.lower
#print axioms P306.CountRec.lower
#check P306.CountConv.series
#print axioms P306.CountConv.series
#check P306.CountConv.differential
#print axioms P306.CountConv.differential
#check P306.CountConv.toRec
#print axioms P306.CountConv.toRec
#check P306.Move.weight
#print axioms P306.Move.weight
#check P306.Move.weight_nonneg
#print axioms P306.Move.weight_nonneg
#check P306.Move.hasSum_weight
#print axioms P306.Move.hasSum_weight
#check P306.Move.positive_unique
#print axioms P306.Move.positive_unique
#check P306.Move.win_lower
#print axioms P306.Move.win_lower
#check P306.provedRate
#print axioms P306.provedRate
#check P306.uniformly_all
#print axioms P306.uniformly_all
#check P306.Query.mem_queryTrees
#print axioms P306.Query.mem_queryTrees
#check P306.Query.W_summable
#print axioms P306.Query.W_summable
#check P306.Query.W_bound
#print axioms P306.Query.W_bound
#check P306.Query.W_hasSum
#print axioms P306.Query.W_hasSum
#check P306.Query.leftChain_spec
#print axioms P306.Query.leftChain_spec
#check P306.Query.chain_only
#print axioms P306.Query.chain_only
#check P306.Query.positive_split
#print axioms P306.Query.positive_split
#check P306.Query.W_free_false
#print axioms P306.Query.W_free_false
#check P306.Query.W_free_true
#print axioms P306.Query.W_free_true
#check P306.Query.W_free
#print axioms P306.Query.W_free
#check P306.Query.W_base
#print axioms P306.Query.W_base
#check P306.Query.W_signed
#print axioms P306.Query.W_signed
#check P306.Query.saturated_chain
#print axioms P306.Query.saturated_chain
#check P306.finite_trees
#print axioms P306.finite_trees
#check P306.mem_trees
#print axioms P306.mem_trees
#check P306.trees_zero
#print axioms P306.trees_zero
#check P306.mem_roots
#print axioms P306.mem_roots
#check P306.roots_flip
#print axioms P306.roots_flip
#check P306.card_roots
#print axioms P306.card_roots
#check P306.trees_union
#print axioms P306.trees_union
#check P306.card_trees
#print axioms P306.card_trees
#check P306.mem_rights
#print axioms P306.mem_rights
#check P306.blocks_disjoint
#print axioms P306.blocks_disjoint
#check P306.roots_blocks
#print axioms P306.roots_blocks
#check P306.a_zero
#print axioms P306.a_zero
#check P306.a_product
#print axioms P306.a_product
#check P306.a_step
#print axioms P306.a_step
#check P306.ha
#print axioms P306.ha
#check P306.Query.kindMass_nonneg
#print axioms P306.Query.kindMass_nonneg
#check P306.Query.mixed_hasSum
#print axioms P306.Query.mixed_hasSum
#check P306.Query.kind_chain_iff
#print axioms P306.Query.kind_chain_iff
#check P306.Query.leftChain_injective
#print axioms P306.Query.leftChain_injective
#check P306.Query.chain_hasSum
#print axioms P306.Query.chain_hasSum
#check P306.Query.kind_hasSum
#print axioms P306.Query.kind_hasSum
#check P306.Query.skip_chain
#print axioms P306.Query.skip_chain
#check P306.Query.mem_branches
#print axioms P306.Query.mem_branches
#check P306.Query.kind_fits
#print axioms P306.Query.kind_fits
#check P306.Query.mixed_iff
#print axioms P306.Query.mixed_iff
#check P306.Query.kind_accepts
#print axioms P306.Query.kind_accepts
#check P306.Query.branch_iff
#print axioms P306.Query.branch_iff
#check P306.Query.positive_height
#print axioms P306.Query.positive_height
#check P306.Query.node_hasSum
#print axioms P306.Query.node_hasSum
#check P306.Query.group_iff
#print axioms P306.Query.group_iff
#check P306.Query.group_hasSum
#print axioms P306.Query.group_hasSum
#check P306.Query.split_nodeMass
#print axioms P306.Query.split_nodeMass
#check P306.Query.chainPair_summable
#print axioms P306.Query.chainPair_summable
#check P306.Query.W_groups
#print axioms P306.Query.W_groups
#check P306.Query.leftChain_prefix
#print axioms P306.Query.leftChain_prefix
#check P306.Query.chainPair_vector
#print axioms P306.Query.chainPair_vector
#check P306.Query.positive_chainPair_zero
#print axioms P306.Query.positive_chainPair_zero
#check P306.Query.chainPair_value
#print axioms P306.Query.chainPair_value
#check P306.Query.negative_chainPair
#print axioms P306.Query.negative_chainPair
#check P306.Query.W_masses
#print axioms P306.Query.W_masses
#check P306.Tail.Safe.pair
#print axioms P306.Tail.Safe.pair
#check P306.Tail.Safe.cover
#print axioms P306.Tail.Safe.cover
#check P306.Tail.safe_blocks
#print axioms P306.Tail.safe_blocks
#check P306.Tail.safe_sign
#print axioms P306.Tail.safe_sign
#check P306.Tail.card_block
#print axioms P306.Tail.card_block
#check P306.Tail.right_inL
#print axioms P306.Tail.right_inL
#check P306.Tail.forward
#print axioms P306.Tail.forward
#check P306.Tail.forced
#print axioms P306.Tail.forced
#check P306.Tail.backwards
#print axioms P306.Tail.backwards
#check P306.Tail.safe_inR
#print axioms P306.Tail.safe_inR
#check P306.Tail.safe_postL
#print axioms P306.Tail.safe_postL
#check P306.Tail.safe_postR
#print axioms P306.Tail.safe_postR
#check P306.Tail.five
#print axioms P306.Tail.five
#check P306.Tail.finite_card_tail
#print axioms P306.Tail.finite_card_tail
#check P306.finite_tail
#print axioms P306.finite_tail
#check P306.finite_tail_min
#print axioms P306.finite_tail_min
#check P306.Stop.law_uniform_bound
#print axioms P306.Stop.law_uniform_bound
#check P306.Stop.law_tail
#print axioms P306.Stop.law_tail
#check P306.uniform_one
#print axioms P306.uniform_one
#check P306.event_le_tv
#print axioms P306.event_le_tv
#check P306.tv_bound
#print axioms P306.tv_bound
#check P306.tv_threshold
#print axioms P306.tv_threshold
#check P306.tv_epsilon
#print axioms P306.tv_epsilon
#check P306.tv_tendsto
#print axioms P306.tv_tendsto
#check P306.uniform_law
#print axioms P306.uniform_law
#check P306.tv_rational
#print axioms P306.tv_rational
#check P306.Tree.breadth_recovery
#print axioms P306.Tree.breadth_recovery
#check P306.unique_completion
#print axioms P306.unique_completion
#check P306.same_vector
#print axioms P306.same_vector
#check P306.Stop.dominate
#print axioms P306.Stop.dominate
#check P306.Stop.summable_mass
#print axioms P306.Stop.summable_mass
#check P306.State.recover
#print axioms P306.State.recover
#check P306.State.lower
#print axioms P306.State.lower
#check P306.stop_deficit
#print axioms P306.stop_deficit
#check P306.tv_rate
#print axioms P306.tv_rate
#check P306.CountConv
#print axioms P306.CountConv
#check P306.CountRec
#print axioms P306.CountRec
#check P306.Frame
#print axioms P306.Frame
#check P306.Frame.put
#print axioms P306.Frame.put
#check P306.Frame.side
#print axioms P306.Frame.side
#check P306.Frame.sign
#print axioms P306.Frame.sign
#check P306.JointClaim
#print axioms P306.JointClaim
#check P306.Move
#print axioms P306.Move
#check P306.Move.frame
#print axioms P306.Move.frame
#check P306.Move.side
#print axioms P306.Move.side
#check P306.Move.win
#print axioms P306.Move.win
#check P306.Order
#print axioms P306.Order
#check P306.Q2.a
#print axioms P306.Q2.a
#check P306.Query.Projection.base
#print axioms P306.Query.Projection.base
#check P306.Query.Recursions.initial
#print axioms P306.Query.Recursions.initial
#check P306.Query.W
#print axioms P306.Query.W
#check P306.Query.actualW
#print axioms P306.Query.actualW
#check P306.Query.add_share
#print axioms P306.Query.add_share
#check P306.Query.all_pos_bfs
#print axioms P306.Query.all_pos_bfs
#check P306.Query.base_rep
#print axioms P306.Query.base_rep
#check P306.Query.bfs_rep
#print axioms P306.Query.bfs_rep
#check P306.Query.chainFormula
#print axioms P306.Query.chainFormula
#check P306.Query.chainPairMass
#print axioms P306.Query.chainPairMass
#check P306.Query.child_rep
#print axioms P306.Query.child_rep
#check P306.Query.contrib
#print axioms P306.Query.contrib
#check P306.Query.contrib_eq
#print axioms P306.Query.contrib_eq
#check P306.Query.contrib_sum
#print axioms P306.Query.contrib_sum
#check P306.Query.coord
#print axioms P306.Query.coord
#check P306.Query.dfs_rep
#print axioms P306.Query.dfs_rep
#check P306.Query.fill
#print axioms P306.Query.fill
#check P306.Query.fill_kind
#print axioms P306.Query.fill_kind
#check P306.Query.fill_legal
#print axioms P306.Query.fill_legal
#check P306.Query.fill_neg
#print axioms P306.Query.fill_neg
#check P306.Query.fill_root
#print axioms P306.Query.fill_root
#check P306.Query.fit_root
#print axioms P306.Query.fit_root
#check P306.Query.fits
#print axioms P306.Query.fits
#check P306.Query.free_negative
#print axioms P306.Query.free_negative
#check P306.Query.groupMass
#print axioms P306.Query.groupMass
#check P306.Query.inserted
#print axioms P306.Query.inserted
#check P306.Query.kind
#print axioms P306.Query.kind
#check P306.Query.kindMass
#print axioms P306.Query.kindMass
#check P306.Query.kind_mixed
#print axioms P306.Query.kind_mixed
#check P306.Query.kind_nil
#print axioms P306.Query.kind_nil
#check P306.Query.kind_root
#print axioms P306.Query.kind_root
#check P306.Query.kind_zero
#print axioms P306.Query.kind_zero
#check P306.Query.last_rep
#print axioms P306.Query.last_rep
#check P306.Query.leftChain
#print axioms P306.Query.leftChain
#check P306.Query.matchesW
#print axioms P306.Query.matchesW
#check P306.Query.mixedKind
#print axioms P306.Query.mixedKind
#check P306.Query.nodeMass
#print axioms P306.Query.nodeMass
#check P306.Query.orient
#print axioms P306.Query.orient
#check P306.Query.orient_allowed
#print axioms P306.Query.orient_allowed
#check P306.Query.pass_base
#print axioms P306.Query.pass_base
#check P306.Query.pass_other
#print axioms P306.Query.pass_other
#check P306.Query.pass_root
#print axioms P306.Query.pass_root
#check P306.Query.pass_shift
#print axioms P306.Query.pass_shift
#check P306.Query.positive_card
#print axioms P306.Query.positive_card
#check P306.Query.queryTrees
#print axioms P306.Query.queryTrees
#check P306.Query.query_bound
#print axioms P306.Query.query_bound
#check P306.Query.read_shift
#print axioms P306.Query.read_shift
#check P306.Query.rep
#print axioms P306.Query.rep
#check P306.Query.root_rep
#print axioms P306.Query.root_rep
#check P306.Query.run_ok
#print axioms P306.Query.run_ok
#check P306.Query.sat_height
#print axioms P306.Query.sat_height
#check P306.Query.share
#print axioms P306.Query.share
#check P306.Query.sign
#print axioms P306.Query.sign
#check P306.Query.skip_side
#print axioms P306.Query.skip_side
#check P306.Query.subvector
#print axioms P306.Query.subvector
#check P306.Query.vPart
#print axioms P306.Query.vPart
#check P306.Query.vTotal
#print axioms P306.Query.vTotal
#check P306.Query.vpart_sum
#print axioms P306.Query.vpart_sum
#check P306.Query.vstep
#print axioms P306.Query.vstep
#check P306.Query.word_count
#print axioms P306.Query.word_count
#check P306.Renewal.Joint
#print axioms P306.Renewal.Joint
#check P306.Renewal.V
#print axioms P306.Renewal.V
#check P306.Renewal.V_univ
#print axioms P306.Renewal.V_univ
#check P306.Renewal.area
#print axioms P306.Renewal.area
#check P306.Renewal.area_lower
#print axioms P306.Renewal.area_lower
#check P306.Renewal.area_nonneg
#print axioms P306.Renewal.area_nonneg
#check P306.Renewal.area_sum
#print axioms P306.Renewal.area_sum
#check P306.Renewal.covers
#print axioms P306.Renewal.covers
#check P306.Renewal.dominated
#print axioms P306.Renewal.dominated
#check P306.Renewal.event_compl
#print axioms P306.Renewal.event_compl
#check P306.Renewal.event_nonneg
#print axioms P306.Renewal.event_nonneg
#check P306.Renewal.event_sum
#print axioms P306.Renewal.event_sum
#check P306.Renewal.joint_total
#print axioms P306.Renewal.joint_total
#check P306.Renewal.mass
#print axioms P306.Renewal.mass
#check P306.Renewal.nonneg
#print axioms P306.Renewal.nonneg
#check P306.Renewal.renewal
#print axioms P306.Renewal.renewal
#check P306.Renewal.restart
#print axioms P306.Renewal.restart
#check P306.Renewal.restrict_eq
#print axioms P306.Renewal.restrict_eq
#check P306.Renewal.seen
#print axioms P306.Renewal.seen
#check P306.Renewal.seen_of_covers
#print axioms P306.Renewal.seen_of_covers
#check P306.Renewal.start_value
#print axioms P306.Renewal.start_value
#check P306.Renewal.state_lower
#print axioms P306.Renewal.state_lower
#check P306.Renewal.total
#print axioms P306.Renewal.total
#check P306.Renewal.unique
#print axioms P306.Renewal.unique
#check P306.Renewal.updated
#print axioms P306.Renewal.updated
#check P306.Result
#print axioms P306.Result
#check P306.RowKernel.Gap.pos
#print axioms P306.RowKernel.Gap.pos
#check P306.S
#print axioms P306.S
#check P306.State
#print axioms P306.State
#check P306.State.Wins
#print axioms P306.State.Wins
#check P306.State.acceptsStop
#print axioms P306.State.acceptsStop
#check P306.State.gain_sum
#print axioms P306.State.gain_sum
#check P306.State.gained
#print axioms P306.State.gained
#check P306.State.hits_child
#print axioms P306.State.hits_child
#check P306.State.holes
#print axioms P306.State.holes
#check P306.State.holes_ge
#print axioms P306.State.holes_ge
#check P306.State.initial
#print axioms P306.State.initial
#check P306.State.inside
#print axioms P306.State.inside
#check P306.State.inside_pos
#print axioms P306.State.inside_pos
#check P306.State.inside_sum
#print axioms P306.State.inside_sum
#check P306.State.leaf
#print axioms P306.State.leaf
#check P306.State.miss
#print axioms P306.State.miss
#check P306.State.missing
#print axioms P306.State.missing
#check P306.State.missing_le
#print axioms P306.State.missing_le
#check P306.State.next_le
#print axioms P306.State.next_le
#check P306.State.normalized
#print axioms P306.State.normalized
#check P306.State.parent
#print axioms P306.State.parent
#check P306.State.part
#print axioms P306.State.part
#check P306.State.push
#print axioms P306.State.push
#check P306.State.side_loss
#print axioms P306.State.side_loss
#check P306.State.stake
#print axioms P306.State.stake
#check P306.State.stake_child
#print axioms P306.State.stake_child
#check P306.State.stake_pos
#print axioms P306.State.stake_pos
#check P306.State.start
#print axioms P306.State.start
#check P306.State.unique
#print axioms P306.State.unique
#check P306.State.valid
#print axioms P306.State.valid
#check P306.State.value
#print axioms P306.State.value
#check P306.State.wtotal
#print axioms P306.State.wtotal
#check P306.State.zeros
#print axioms P306.State.zeros
#check P306.Stop
#print axioms P306.Stop
#check P306.Stop.below
#print axioms P306.Stop.below
#check P306.Stop.excess
#print axioms P306.Stop.excess
#check P306.Stop.fiber
#print axioms P306.Stop.fiber
#check P306.Stop.fiber_card
#print axioms P306.Stop.fiber_card
#check P306.Stop.law_compl
#print axioms P306.Stop.law_compl
#check P306.Stop.mass
#print axioms P306.Stop.mass
#check P306.Stop.mass_nonneg
#print axioms P306.Stop.mass_nonneg
#check P306.Stop.partial_le
#print axioms P306.Stop.partial_le
#check P306.Stop.restrict
#print axioms P306.Stop.restrict
#check P306.Stop.rpos
#print axioms P306.Stop.rpos
#check P306.Stop.rsum
#print axioms P306.Stop.rsum
#check P306.Stop.seen
#print axioms P306.Stop.seen
#check P306.Stop.seen_eq
#print axioms P306.Stop.seen_eq
#check P306.Stop.separate
#print axioms P306.Stop.separate
#check P306.Stop.total_le
#print axioms P306.Stop.total_le
#check P306.Stop.tv
#print axioms P306.Stop.tv
#check P306.Stop.valid
#print axioms P306.Stop.valid
#check P306.TVBound
#print axioms P306.TVBound
#check P306.Tail.Safe
#print axioms P306.Tail.Safe
#check P306.Tail.block
#print axioms P306.Tail.block
#check P306.Tail.card_block_pos
#print axioms P306.Tail.card_block_pos
#check P306.Tail.disjoint_blocks
#print axioms P306.Tail.disjoint_blocks
#check P306.Tail.flip_right
#print axioms P306.Tail.flip_right
#check P306.Tail.inL
#print axioms P306.Tail.inL
#check P306.Tail.inR
#print axioms P306.Tail.inR
#check P306.Tail.length_ino
#print axioms P306.Tail.length_ino
#check P306.Tail.length_post
#print axioms P306.Tail.length_post
#check P306.Tail.length_pre
#print axioms P306.Tail.length_pre
#check P306.Tail.mem_block
#print axioms P306.Tail.mem_block
#check P306.Tail.parentOf
#print axioms P306.Tail.parentOf
#check P306.Tail.postL
#print axioms P306.Tail.postL
#check P306.Tail.postR
#print axioms P306.Tail.postR
#check P306.Tail.reverse_block
#print axioms P306.Tail.reverse_block
#check P306.Tail.run_append
#print axioms P306.Tail.run_append
#check P306.Tail.run_le
#print axioms P306.Tail.run_le
#check P306.Tail.run_prefix
#print axioms P306.Tail.run_prefix
#check P306.Tail.safe_nil
#print axioms P306.Tail.safe_nil
#check P306.Tail.top
#print axioms P306.Tail.top
#check P306.Tail.tree_blocks
#print axioms P306.Tail.tree_blocks
#check P306.Tail.undoSign
#print axioms P306.Tail.undoSign
#check P306.Tail.withSign
#print axioms P306.Tail.withSign
#check P306.Tree
#print axioms P306.Tree
#check P306.Tree.accepts
#print axioms P306.Tree.accepts
#check P306.Tree.below
#print axioms P306.Tree.below
#check P306.Tree.flipSign
#print axioms P306.Tree.flipSign
#check P306.Tree.ino
#print axioms P306.Tree.ino
#check P306.Tree.joinRows
#print axioms P306.Tree.joinRows
#check P306.Tree.p
#print axioms P306.Tree.p
#check P306.Tree.p_pos_node
#print axioms P306.Tree.p_pos_node
#check P306.Tree.post
#print axioms P306.Tree.post
#check P306.Tree.pre
#print axioms P306.Tree.pre
#check P306.Tree.q
#print axioms P306.Tree.q
#check P306.Tree.rootIs
#print axioms P306.Tree.rootIs
#check P306.Tree.rows_nil
#print axioms P306.Tree.rows_nil
#check P306.Tree.run
#print axioms P306.Tree.run
#check P306.Tree.run_stop
#print axioms P306.Tree.run_stop
#check P306.a
#print axioms P306.a
#check P306.card_nodeBlock
#print axioms P306.card_nodeBlock
#check P306.card_rights
#print axioms P306.card_rights
#check P306.card_trees_all
#print axioms P306.card_trees_all
#check P306.charge
#print axioms P306.charge
#check P306.charge_pos
#print axioms P306.charge_pos
#check P306.charge_sum
#print axioms P306.charge_sum
#check P306.cost
#print axioms P306.cost
#check P306.cost_append
#print axioms P306.cost_append
#check P306.count_plug
#print axioms P306.count_plug
#check P306.doneAt
#print axioms P306.doneAt
#check P306.finiteLaw_le_one
#print axioms P306.finiteLaw_le_one
#check P306.finite_compl
#print axioms P306.finite_compl
#check P306.firstStop
#print axioms P306.firstStop
#check P306.fixed
#print axioms P306.fixed
#check P306.fixed_neg
#print axioms P306.fixed_neg
#check P306.fixed_plug
#print axioms P306.fixed_plug
#check P306.fixed_prefix
#print axioms P306.fixed_prefix
#check P306.fixed_suffix
#print axioms P306.fixed_suffix
#check P306.flip_accepts
#print axioms P306.flip_accepts
#check P306.flip_count
#print axioms P306.flip_count
#check P306.flip_legal
#print axioms P306.flip_legal
#check P306.flip_root
#print axioms P306.flip_root
#check P306.flip_twice
#print axioms P306.flip_twice
#check P306.gf_one
#print axioms P306.gf_one
#check P306.hits
#print axioms P306.hits
#check P306.mem_nodeBlock
#print axioms P306.mem_nodeBlock
#check P306.neg
#print axioms P306.neg
#check P306.nodeBlock
#print axioms P306.nodeBlock
#check P306.plug
#print axioms P306.plug
#check P306.plug_append
#print axioms P306.plug_append
#check P306.plug_unique_aux
#print axioms P306.plug_unique_aux
#check P306.population_pos
#print axioms P306.population_pos
#check P306.rights
#print axioms P306.rights
#check P306.roots
#print axioms P306.roots
#check P306.roots_disjoint
#print axioms P306.roots_disjoint
#check P306.roots_zero
#print axioms P306.roots_zero
#check P306.stepGF
#print axioms P306.stepGF
#check P306.topLabel
#print axioms P306.topLabel
#check P306.trees
#print axioms P306.trees
#check P306.tvRate
#print axioms P306.tvRate
#check P306.wins
#print axioms P306.wins
#check P306.word
#print axioms P306.word
#check P306.word_neg
#print axioms P306.word_neg
#check P306.word_put
#print axioms P306.word_put
