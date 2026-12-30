import Trees
import Convolution
import Mathlib.Data.Finset.Prod

/-! Exact finite populations of signed trees. The size-zero tree has no root. -/
namespace P306
open P306.Tree
noncomputable section

/-- A finite bound on both subtrees suffices, with no choice of shape or signs. -/
private theorem bounded (n : ℕ) :
    ∃ s : Finset Tree, ∀ t : Tree, t.count ≤ n → t ∈ s := by
  induction n with
  | zero =>
    refine ⟨{nil}, ?_⟩
    rintro (_ | ⟨b,l,r⟩) h
    · exact Finset.mem_singleton_self _
    · simp only [count] at h
      omega
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨insert nil (((Finset.univ : Finset Bool) ×ˢ (s ×ˢ s)).image
      (fun p => node p.1 p.2.1 p.2.2)), ?_⟩
    rintro (_ | ⟨b,l,r⟩) h
    · exact Finset.mem_insert_self _ _
    · simp only [count] at h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(b,l,r),
        Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨hs l (by omega), hs r (by omega)⟩⟩, rfl⟩)

theorem finite_trees (n : ℕ) :
    {t : Tree | t.legal ∧ t.count = n}.Finite := by
  obtain ⟨s, hs⟩ := bounded n
  exact s.finite_toSet.subset (fun t h => hs t (le_of_eq h.2))

def trees (n : ℕ) : Finset Tree := (finite_trees n).toFinset

@[simp] theorem mem_trees {n : ℕ} {t : Tree} :
    t ∈ trees n ↔ t.legal ∧ t.count = n := by simp [trees]

@[simp] theorem trees_zero : trees 0 = {nil} := by
  ext t
  cases t with
  | nil => simp [legal, count]
  | node => simp [count]

def Tree.rootIs (b : Bool) : Tree → Prop
  | nil => False
  | node c _ _ => c = b

open scoped Classical in
def roots (b : Bool) (n : ℕ) : Finset Tree := (trees n).filter (Tree.rootIs b)

@[simp] theorem mem_roots {b : Bool} {n : ℕ} {t : Tree} :
    t ∈ roots b n ↔ (t.legal ∧ t.count = n) ∧ t.rootIs b := by
  simp [roots]

@[simp] theorem roots_zero (b : Bool) : roots b 0 = ∅ := by
  simp [roots, rootIs]

def Tree.flipSign : Tree → Tree
  | nil => nil
  | node b l r => node (!b) l.flipSign r.flipSign

theorem flip_twice : Function.Involutive Tree.flipSign := by
  intro t
  induction t <;> simp_all [flipSign]

@[simp] theorem flip_count (t : Tree) : t.flipSign.count = t.count := by
  induction t <;> simp_all [flipSign, count]

@[simp] theorem flip_accepts (b : Bool) (t : Tree) :
    t.flipSign.accepts (!b) ↔ t.accepts b := by
  cases t <;> simp [flipSign, accepts]

@[simp] theorem flip_legal (t : Tree) : t.flipSign.legal ↔ t.legal := by
  induction t <;> simp_all [flipSign, legal]

@[simp] theorem flip_root (b : Bool) (t : Tree) :
    t.flipSign.rootIs (!b) ↔ t.rootIs b := by
  cases t <;> simp [flipSign, rootIs]

theorem roots_flip (b : Bool) (n : ℕ) :
    (roots b n).image Tree.flipSign = roots (!b) n := by
  ext t
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa using hu
  · intro h
    refine ⟨t.flipSign, ?_, flip_twice _⟩
    rw [mem_roots, flip_legal, flip_count]
    have H := flip_root (!b) t
    rw [Bool.not_not] at H
    rwa [H, ← mem_roots]

def a (n : ℕ) : ℝ := (roots true n).card

@[simp] theorem a_zero : a 0 = 0 := by simp [a]

theorem card_roots (b : Bool) (n : ℕ) : ((roots b n).card : ℝ) = a n := by
  cases b
  · change ((roots (!true) n).card : ℝ) = a n
    rw [← roots_flip, Finset.card_image_of_injective _ flip_twice.injective]
    rfl
  · rfl

theorem roots_disjoint (n : ℕ) : Disjoint (roots true n) (roots false n) := by
  apply Finset.disjoint_left.mpr
  intro t h k
  have H := (mem_roots.mp h).2
  have K := (mem_roots.mp k).2
  cases t <;> simp_all [rootIs]

theorem trees_union (n : ℕ) (hn : 0 < n) :
    trees n = roots true n ∪ roots false n := by
  ext t
  cases t with
  | nil => simp [count, hn.ne]
  | node b l r => cases b <;> simp [rootIs]

theorem card_trees (n : ℕ) (hn : 0 < n) : ((trees n).card : ℝ) = 2 * a n := by
  rw [trees_union n hn, Finset.card_union_of_disjoint (roots_disjoint n),
    Nat.cast_add, card_roots, card_roots, two_mul]

/-- Allowed right subtrees for parent sign b, including the empty tree. -/
def rights (b : Bool) (n : ℕ) : Finset Tree :=
  if n = 0 then {nil} else roots (!b) n

@[simp] theorem mem_rights {b : Bool} {n : ℕ} {t : Tree} :
    t ∈ rights b n ↔ (t.legal ∧ t.count = n) ∧ t.accepts b := by
  by_cases hn : n = 0
  · subst n
    cases t <;> simp [rights, legal, count, accepts]
  · cases t with
    | nil => simp [rights, hn, Ne.symm hn, count, rootIs]
    | node c l r => cases b <;> cases c <;> simp [rights, hn, rootIs, accepts]

theorem card_rights (b : Bool) (n : ℕ) :
    ((rights b n).card : ℝ) = (if n = 0 then 1 else 0) + a n := by
  by_cases hn : n = 0
  · simp [rights, hn]
  · simp [rights, hn, card_roots]

theorem card_trees_all (n : ℕ) :
    ((trees n).card : ℝ) = (if n = 0 then 1 else 0) + 2 * a n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, card_trees n (Nat.pos_of_ne_zero hn)]

def nodeBlock (b : Bool) (i j : ℕ) : Finset Tree :=
  ((trees i) ×ˢ (rights b j)).image (fun p => node b p.1 p.2)

theorem mem_nodeBlock {b : Bool} {i j : ℕ} {t : Tree} :
    t ∈ nodeBlock b i j ↔
      ∃ l r, l ∈ trees i ∧ r ∈ rights b j ∧ node b l r = t := by
  simp only [nodeBlock, Finset.mem_image, Prod.exists, Finset.mem_product, and_assoc]

theorem card_nodeBlock (b : Bool) (i j : ℕ) :
    (nodeBlock b i j).card = (trees i).card * (rights b j).card := by
  unfold nodeBlock
  rw [Finset.card_image_of_injective, Finset.card_product]
  rintro ⟨l,r⟩ ⟨l',r'⟩ h
  simp_all

theorem blocks_disjoint (b : Bool) (n : ℕ) :
    (↑(Finset.range (n+1)) : Set ℕ).PairwiseDisjoint (fun i => nodeBlock b i (n-i)) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro t hi hj
  obtain ⟨l, r, hl, _, rfl⟩ := mem_nodeBlock.mp hi
  obtain ⟨l', r', hl', _, he⟩ := mem_nodeBlock.mp hj
  cases he
  exact hij ((mem_trees.mp hl).2.symm.trans (mem_trees.mp hl').2)

theorem roots_blocks (b : Bool) (n : ℕ) :
    roots b (n+1) = (Finset.range (n+1)).biUnion (fun i => nodeBlock b i (n-i)) := by
  ext t
  rw [mem_roots, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨ht,hc⟩,hb⟩
    cases t with
    | nil => contradiction
    | node c l r =>
      change c = b at hb
      subst c
      simp only [count] at hc
      obtain ⟨hl,hr,ha⟩ := ht
      refine ⟨l.count, Finset.mem_range.mpr (by omega), mem_nodeBlock.mpr
        ⟨l,r,mem_trees.mpr ⟨hl,rfl⟩, mem_rights.mpr ⟨⟨hr,by omega⟩,ha⟩, rfl⟩⟩
  · rintro ⟨i,hi,ht⟩
    obtain ⟨l,r,hl,hr,rfl⟩ := mem_nodeBlock.mp ht
    obtain ⟨hl,hcl⟩ := mem_trees.mp hl
    obtain ⟨⟨hr,hcr⟩,ha⟩ := mem_rights.mp hr
    have := Finset.mem_range.mp hi
    exact ⟨⟨⟨hl,hr,ha⟩,by simp only [count]; omega⟩,rfl⟩

theorem a_product (n : ℕ) :
    a (n+1) = ∑ i ∈ Finset.range (n+1),
      ((if i = 0 then 1 else 0) + 2 * a i) * ((if n-i = 0 then 1 else 0) + a (n-i)) := by
  rw [← card_roots true, roots_blocks, Finset.card_biUnion (blocks_disjoint true n), Nat.cast_sum]
  simp only [card_nodeBlock, Nat.cast_mul, card_trees_all, card_rights]

/-- Separate the empty choices at the two endpoints before collecting the convolution. -/
theorem a_step (n : ℕ) :
    a (n+1) = (if n = 0 then 1 else 0) + 3 * a n +
      2 * ∑ i ∈ Finset.range (n+1), a i * a (n-i) := by
  calc
    a (n+1) = ∑ i ∈ Finset.range (n+1),
        ((if i = 0 then (if n = 0 then 1 else 0) + a n else 0) +
         (if i = n then 2 * a n else 0) + 2 * (a i * a (n - i))) := by
      rw [a_product]
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      by_cases hi0 : i = 0
      · subst i
        simp
        intro h
        simp [← h]
      by_cases hin : i = n
      · subst i
        simp [hi0]
      · have hni : n - i ≠ 0 := by omega
        simp [hin, hi0, hni, mul_assoc]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      ring

theorem ha : CountConv a := ⟨a_zero, a_step⟩

end
end P306
