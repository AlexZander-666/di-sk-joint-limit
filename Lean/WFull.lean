import WGroup
import QueryLaw

namespace P306.Query
open P306.Tree Finset
open scoped Classical
noncomputable section
local notation "ρ" => (3 - 2 * Real.sqrt 2)

theorem leftChain_prefix (d : Bool) (o : Order) (n : ℕ) (v : List Bool) :
    run (word d o (leftChain n) ++ v) = n + run v := by
  rw [run_ok, word_count,(leftChain_spec n).2.2]
  exact fun h => (leftChain_spec n).2.1 ((word_neg d o _).mp h)

theorem chainPair_vector (i j : ℕ) :
    (node false (leftChain i) (leftChain j)).X = chainVector i j := by
  funext k
  fin_cases k
  · rfl
  · rfl
  · exact (leftChain_prefix false .middle i (false :: (leftChain j).ino false)).trans
      (Nat.add_zero _)
  · exact (leftChain_prefix true .middle j (false :: (leftChain i).ino true)).trans
      (Nat.add_zero _)
  · change run ((word false .last (leftChain i) ++ word false .last (leftChain j)) ++
      [false]) = i + j
    rw [List.append_assoc,leftChain_prefix,leftChain_prefix]
    rfl
  · change run ((word true .last (leftChain j) ++ word true .last (leftChain i)) ++
      [false]) = i + j
    rw [List.append_assoc,leftChain_prefix,leftChain_prefix]
    exact Nat.add_comm _ _
  · rfl
  · rfl

theorem positive_chainPair_zero (q : request) :
    (∑' v, chainPairMass true q v) = 0 := by
  refine (tsum_congr (g := fun _ : Tree × Tree => (0:ℝ)) ?_).trans tsum_zero
  rintro ⟨l,r⟩
  simp only [chainPairMass,nodeMass,matchesW,neg,Bool.true_eq_false,false_or]
  split_ifs <;> first | rfl | tauto

theorem chainPair_value (q : request) (i j : ℕ) :
    chainPairMass false q (leftChain i,leftChain j) =
      if accepts q (chainVector i j) then Q2.rho.val ^ (1+(i+j)) else 0 := by
  have hr : (leftChain j).accepts false := by cases j <;> simp [leftChain,Tree.accepts]
  obtain ⟨li,ni,ci⟩ := leftChain_spec i
  obtain ⟨lj,nj,cj⟩ := leftChain_spec j
  simp only [chainPairMass,ni,nj,not_false_eq_true,true_and,if_true,nodeMass,matchesW,
    legal,li,lj,hr,rootIs,neg,true_or,chainPair_vector,Q2.rho_val,count,ci,cj,Nat.add_assoc]

theorem negative_chainPair (q : request) :
    (∑' v, chainPairMass false q v) =
      ∑' i : ℕ, ∑' j : ℕ, if accepts q (chainVector i j) then Q2.rho.val ^ (1+(i+j)) else 0 := by
  let f := fun p : ℕ × ℕ => (leftChain p.1, leftChain p.2)
  have hi : Function.Injective f := by
    intro p r h
    exact Prod.ext (leftChain_injective (congrArg Prod.fst h))
      (leftChain_injective (congrArg Prod.snd h))
  have hz : ∀ v ∉ Set.range f, chainPairMass false q v = 0 := by
    rintro ⟨l,r⟩ h
    simp only [chainPairMass,nodeMass,← ite_and]
    apply if_neg
    rintro ⟨⟨hl,hr⟩,hleg,_⟩
    exact h ⟨(l.count,r.count),Prod.ext (chain_only hleg.1 hl).symm
      (chain_only hleg.2.1 hr).symm⟩
  have H := (hi.hasSum_iff hz).mpr (chainPair_summable false q).hasSum
  rw [← H.tsum_eq, H.summable.tsum_prod]
  simp only [Function.comp_apply,f,chainPair_value]

def chainFormula (q : request) : Prop :=
  (∑' i : ℕ, ∑' j : ℕ, if accepts q (chainVector i j) then Q2.rho.val ^ (1+(i+j)) else 0) =
    (twoChains q).val

theorem W_fullSum {z : request → solution ℝ} (hz : actualW z) {q : request} (hq : q ≠ free)
    (hc : chainFormula q) (s : Bool) : W s q = (fullSum z q s).1 := by
  rw [W_groups hz s hq]
  simp only [fullSum, Prod.fst_add,Prod.fst_sum]
  cases s
  · rw [negative_chainPair,hc]
    rfl
  · rw [positive_chainPair_zero]
    rfl

theorem W_masses {q : request} (hq : q ≠ free) (hc : chainFormula q) :
    (masses q).1 = ((fullSum masses q true).1, (fullSum masses q false).1) := by
  have hz : actualW masses := fun _ => rfl
  exact Prod.ext (W_fullSum hz hq hc true) (W_fullSum hz hq hc false)

end
end P306.Query
