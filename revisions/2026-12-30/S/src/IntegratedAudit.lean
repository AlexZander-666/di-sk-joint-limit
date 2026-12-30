import FullAudit
import Citation
import Lean.Util.CollectAxioms
open P306 P306.Revision
#check P306.Revision.Citation.linear
#print axioms P306.Revision.Citation.linear
#check P306.Revision.Citation.common_depth
#print axioms P306.Revision.Citation.common_depth

set_option maxHeartbeats 4000000 in
open Lean in
run_cmd do
  let env ← getEnv
  let selected : List String := ["Ratio", "Convolution", "Critical", "Gas", "Trees", "Counts", "Prefix", "Move", "Transition", "Route", "W", "Shape", "Cert", "QuerySolve", "Q2", "QueryKernel", "QueryEval", "WBase", "Stable", "PlanBase", "Plan", "QuerySpec", "QueryFull", "WKind", "Mass", "Tail", "Limit", "TailLaw", "TV", "State", "Discount", "Loss", "Bound", "Convergence", "VerifiedTV", "Joint", "QueryLaw", "Factor", "Renewal", "VStep", "QueryStraight", "QuerySplit", "QueryRows", "QueryBridge", "WGroup", "WFull", "QueryChains", "Theorem", "Audit", "Cutoff", "RestartLaw", "Figure", "Calculations", "SmallTrees", "AtomShape", "Controls", "Extension", "StepTail", "Neighborhood", "RandomWords", "LocalTransfer", "Decorations", "RevisionAudit", "SpineSpace", "SpineCaps", "SpineLimit", "Sampling", "Cylinder", "UniqueSpine", "Mirror", "ReversePre", "LeftMirror", "SplitLeft", "Rotate", "Projections", "LawBridge", "SpineTrial", "LawAudit", "FullAudit", "Citation"]
  let modules := env.header.moduleNames
  let mut seen := 0
  for mod in modules, data in env.header.moduleData do
    unless selected.contains mod.toString do continue
    seen := seen + 1
    IO.println s!"MODULE {mod} {data.constants.size}"
    for ci in data.constants do
      let axs ← collectAxioms ci.name
      let mut deps : Array String := #[]
      for dep in ci.getUsedConstantsAsSet do
        if let some i := env.getModuleIdxFor? dep then
          if selected.contains modules[i.toNat]!.toString then
            deps := deps.push dep.toString
      let fields := #[mod.toString, ci.name.toString, String.intercalate "," (axs.toList.map toString)]
      IO.println ("DECL " ++ (toJson (fields ++ deps)).compress)
  unless seen == selected.length do throwError "Incomplete module coverage"
