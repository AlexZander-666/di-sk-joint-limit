import Figure

/-! The arithmetic below is proved by reduction in the kernel. No native oracle.
The bridge to the two actual laws is evaluate_val applied to actual_recursions. -/
namespace P306.Revision
open P306.Query P306.Q2
noncomputable section

def I₀ : request := fun j => if j.val = 2 then some 0 else none
def P₀ : request := fun j => if j.val = 4 then some 0 else none
def Q₀ : request := fun j => if j.val = 5 then some 0 else none
def A₀ : request := fun j => if j.val = 2 ∨ j.val = 4 then some 0 else none
def B₀ : request := fun j => if j.val = 3 ∨ j.val = 5 then some 0 else none

def iVal : solution Q2 := ((⟨-1/2,1/2⟩,⟨1/2,0⟩),(⟨-1,1⟩,⟨2,-1⟩))
def pVal : solution Q2 := ((⟨-1/4,3/8⟩,⟨1/4,1/8⟩),(⟨1/2,0⟩,⟨1/2,0⟩))
def qVal : solution Q2 := ((⟨1,-1/2⟩,⟨-1,1⟩),(⟨9,-6⟩,⟨-8,6⟩))
def aVal : solution Q2 := ((⟨-3/8,3/8⟩,⟨3/8,0⟩),(⟨-1/4,3/8⟩,⟨5/4,-5/8⟩))
def bVal : solution Q2 := ((⟨1/2,-1/4⟩,⟨0,1/4⟩),(⟨9/2,-3⟩,⟨-5/2,2⟩))

theorem exact_values :
    evaluate I₀ = iVal ∧ evaluate P₀ = pVal ∧ evaluate Q₀ = qVal ∧
    evaluate A₀ = aVal ∧ evaluate B₀ = bVal := by decide +kernel

theorem actual_values :
    masses I₀ = dualVal iVal ∧ masses P₀ = dualVal pVal ∧ masses Q₀ = dualVal qVal ∧
    masses A₀ = dualVal aVal ∧ masses B₀ = dualVal bVal := by
  obtain ⟨hi,hp,hq,ha,hb⟩ := exact_values
  simp only [← evaluate_val actual_recursions,hi,hp,hq,ha,hb,and_self]

def α₀ : Q2 := rho * (1 + tau)
theorem iop_rows :
    straight I₀ false = α₀ ∧ straightMarked I₀ false = rho ∧
    straight I₀ true = 0 ∧ straightMarked I₀ true = 0 ∧
    rhs id evaluate I₀ = ((0,α₀),(0,rho)) := by decide +kernel

theorem iop_sums :
    W true I₀ + W false I₀ = 1 / Real.sqrt 2 ∧
    V true I₀ + V false I₀ = 1 ∧ Stop.law (event I₀) = 1/2 := by
  change (masses I₀).1.1 + (masses I₀).1.2 = _ ∧
    (masses I₀).2.1 + (masses I₀).2.2 = _ ∧ _
  rw [← mass_law, eventMass, actual_values.1, ← tau_val]
  norm_num [iVal,dualVal,pairVal,tau,val]
  all_goals ring

theorem iop_system :
    let S := W true I₀ + W false I₀
    let T := V true I₀ + V false I₀
    (1 - 2 * α₀.val) * S = α₀.val ∧
    (1 - 2 * α₀.val) * T = rho.val + 2 * rho.val * S ∧
    1 - 2 * α₀.val = Real.sqrt 2 - 1 := by
  dsimp only
  rw [iop_sums.1, iop_sums.2.1, ← tau_val]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : α₀ = ⟨1,-1/2⟩ := by decide +kernel
  rw [he]
  norm_num [val,rho,tau]
  all_goals repeat' apply And.intro
  all_goals first | ring1 | nlinarith only [hs]

/-- Drop just the K₁ W term, retaining the actual marked right hand side. -/
def dropped := average ((K₀ I₀).solve (rhs id evaluate I₀).2)

theorem omitted_term :
    dropped.val = (Real.sqrt 2 - 1)/2 ∧ dropped.val < Stop.law (event I₀) := by
  have he : dropped = ⟨-1/2,1/2⟩ := by decide +kernel
  rw [he,iop_sums.2.2]
  have hu : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  norm_num [val]
  constructor <;> linarith

abbrev Dual := ℝ × ℝ
def Z (r : request) (b : Bool) : Dual := signed (masses r) b
def totalZ (r : request) := Z r true + Z r false
def U : Dual := (tau.val, 1)
def unitZ : Dual := (1,0)
def delta (b : Bool) : Dual := if b then (0,0) else unitZ
def scale (z : Dual) := product rho.val unitZ z
def times (y z : Dual) := product (1:ℝ) y z

/-- The four displayed recurrences, with the u² part discarded by product. -/
theorem zero_rows (b : Bool) :
    Z P₀ b = scale (times (unitZ + U) (totalZ P₀) + Z P₀ (!b) + delta b) ∧
    Z Q₀ b = scale (times (unitZ + U + U) (Z Q₀ (!b)) + totalZ Q₀ + delta b) ∧
    Z A₀ b = scale (times (unitZ + U) (totalZ A₀) + times (delta b) (unitZ + Z P₀ (!b))) ∧
    Z B₀ b = scale (times (unitZ + U + U) (Z B₀ (!b)) + times (delta b) (unitZ + totalZ Q₀)) := by
  obtain ⟨_,hp,hq,ha,hb⟩ := actual_values
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hc : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ,hs]
  cases b <;> simp only [totalZ,Z,hp,hq,ha,hb,signed,scale,delta,times,unitZ,U,
    pVal,qVal,aVal,bVal,dualVal,pairVal,product,Prod.mk.injEq,Prod.fst_add,Prod.snd_add,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]
  all_goals norm_num [rho,tau,val,Prod.ext_iff,product]
  all_goals repeat' apply And.intro
  all_goals ring_nf
  all_goals simp only [hc,hs]
  all_goals ring

theorem exact_children :
    Z A₀ false = (3/8, 5/4 - 5*Real.sqrt 2/8) ∧
    Z B₀ false = (Real.sqrt 2/4, 2*Real.sqrt 2 - 5/2) := by
  obtain ⟨_,_,_,ha,hb⟩ := actual_values
  norm_num [Z,ha,hb,signed,dualVal,pairVal,aVal,bVal,val]
  all_goals repeat' apply And.intro
  all_goals ring

theorem atom_value :
    Stop.law {x} = -4 + 91/32 * Real.sqrt 2 := by
  have he : probability (atom x) = ⟨-4,91/32⟩ := by decide +kernel
  rw [exact_atom,he]
  norm_num [val]

theorem atom_product :
    Stop.law {x} = rho.val / 2 * (times (Z A₀ false) (Z B₀ false)).2 := by
  rw [atom_value,exact_children.1,exact_children.2,rho_val]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hc : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ,hs]
  simp only [times,product]
  ring_nf
  rw [hc,hs]
  ring

end
end P306.Revision
