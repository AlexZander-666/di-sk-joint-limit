import Rotate
import LeftMirror
import Cutoff

namespace P306.Revision.Finite
open P306.Tree Finset
noncomputable section
open scoped Classical
variable {α β : Type}

def Equi (f g : Tree → α) :=
  ∀ (n : ℕ) (D : Set α), ((trees n).filter (fun t => f t ∈ D)).card =
    ((trees n).filter (fun t => g t ∈ D)).card

theorem Equi.map {f g : Tree → α} (h : Equi f g) (a : α → β) :
    Equi (fun t => a (f t)) (fun t => a (g t)) := fun n D => h n (a ⁻¹' D)

def Mark (f g : Result → α) :=
  Equi (fun t => (omi t,f t.X)) (fun t => (omi t,g t.X))
def Plain (f g : Result → α) :=
  Equi (fun t => f t.X) (fun t => g t.X)

theorem Mark.drop {f g : Result → α} (h : Mark f g) : Plain f g :=
  Equi.map h Prod.snd

theorem Plain.events {f g : Result → α} (h : Plain f g) (D : Set α) :
    (∀ n, finiteLaw n (f ⁻¹' D) = finiteLaw n (g ⁻¹' D)) ∧
    Stop.law (f ⁻¹' D) = Stop.law (g ⁻¹' D) := by
  have he (n : ℕ) : finiteLaw n (f ⁻¹' D) = finiteLaw n (g ⁻¹' D) := by
    unfold finiteLaw
    simp only [Set.mem_preimage]
    rw [h n D]
  exact ⟨he,transfer_symmetry f g D (fun n _ => he n)⟩

def OnSize (n : ℕ) (u : Tree → Tree) :=
  ∀ t : Tree, t.legal → t.count = n → (u t).legal ∧ (u t).count = n ∧ u (u t) = t

theorem by_involution (f g : Tree → α) (u : ℕ → Tree → Tree)
    (hu : ∀ n, OnSize n (u n))
    (hx : ∀ n t, t.legal → t.count = n → f (u n t) = g t) :
    Equi f g := by
  intro n D
  have mem (t : Tree) (h : t ∈ trees n) :
      u n t ∈ trees n ∧ u n (u n t) = t ∧ f (u n t) = g t := by
    obtain ⟨hl,hc⟩ := mem_trees.mp h
    obtain ⟨a,b,c⟩ := hu n t hl hc
    exact ⟨mem_trees.mpr ⟨a,b⟩,c,hx n t hl hc⟩
  symm
  apply card_bij' (fun t _ => u n t) (fun t _ => u n t)
  · intro t ht
    obtain ⟨ht,h⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem t ht).1,(mem t ht).2.2.symm ▸ h⟩
  · intro t ht
    obtain ⟨ht,h⟩ := mem_filter.mp ht
    have m := mem t ht
    exact mem_filter.mpr ⟨m.1,by rw [← (mem _ m.1).2.2,m.2.1]; exact h⟩
  · exact fun t ht => (mem t (mem_filter.mp ht).1).2.1
  · exact fun t ht => (mem t (mem_filter.mp ht).1).2.1

def pair (a b : Fin 8) (x : Result) := (x a,x b)
def quad (x : Result) := (x 2,x 0,x 3,x 5)
def quad' (x : Result) := (x 5,x 3,x 0,x 2)

theorem li : Mark (pair 0 5) (pair 5 0) := by
  apply by_involution _ _ (fun _ => rev)
  · exact fun _ t h hc => ⟨rev_legal _ h,(rev_counts t).1.trans hc,rev_sq _⟩
  · intro n t _ _
    exact Prod.ext (rev_counts _).2 (Prod.ext (congrArg run (rev_word t))
      (congrArg run (rev_word' t)))

theorem dong_one : Mark quad quad' := by
  apply by_involution _ _ (fun _ => mirror)
  · exact fun _ t h hc => ⟨mirror_legal _ h,(mirror_counts t).1.trans hc,mirror_sq _⟩
  · intro n t _ _
    obtain ⟨a,b,c,d⟩ := mirror_values t
    simp [quad,quad',a,b,c,d,mirror_counts]

theorem dong_two : Plain (pair 3 4) (pair 4 3) := by
  apply by_involution _ _ (fun _ => turn)
  · exact fun _ t h hc => ⟨turn_legal _ h,(turn_count t).trans hc,turn_sq _ h⟩
  · intro n t h _
    exact Prod.ext (turn_values _ h).2 (turn_values _ h).1

def conjugate (n : ℕ) (t : Tree) := mirror (swapAt n (mirror t))

theorem conjugate_spec (n : ℕ) (t : Tree) (h : t.legal) (hc : t.count = n) :
    (conjugate n t).legal ∧ (conjugate n t).count = n ∧ conjugate n (conjugate n t) = t ∧
    omi (conjugate n t) = omi t ∧ (conjugate n t).X 3 = t.X 5 ∧
      (conjugate n t).X 5 = t.X 3 := by
  obtain ⟨a,b,c,d,e,f⟩ := swap_spec n _ (mirror_legal _ h) (by rw [(mirror_counts t).1,hc])
  change (swapAt n (mirror t)).X 0 = (mirror t).X 2 at d
  change (swapAt n (mirror t)).X 2 = (mirror t).X 0 at e
  unfold conjugate
  refine ⟨mirror_legal _ a,?_,?_,?_,?_,?_⟩
  · rw [(mirror_counts _).1,b,(mirror_counts _).1,hc]
  · rw [mirror_sq,f,mirror_sq]
  · rw [(mirror_counts _).2,c,(mirror_counts _).2]
  · rw [(mirror_values _).2.2.1,d,(mirror_values _).2.1]
  · rw [(mirror_values _).2.2.2,e,(mirror_values _).1]

theorem liu_a : Mark (pair 3 5) (pair 5 3) := by
  apply by_involution _ _ conjugate
  · intro n t h hc
    obtain ⟨a,b,c,_⟩ := conjugate_spec n t h hc
    exact ⟨a,b,c⟩
  · intro n t h hc
    obtain ⟨_,_,_,c,d,e⟩ := conjugate_spec n t h hc
    exact Prod.ext c (Prod.ext d e)

theorem liu_b : Mark (pair 2 5) (pair 5 2) :=
  Equi.map dong_one (fun x => (x.1,x.2.1,x.2.2.2.2))
theorem liu_c : Plain (pair 3 4) (pair 4 3) := dong_two

def one (i : Fin 8) (x : Result) := x i
theorem five : Plain (one 0) (one 5) ∧ Plain (one 2) (one 5) ∧
    Plain (one 3) (one 5) ∧ Plain (one 3) (one 4) :=
  ⟨Equi.map li.drop Prod.fst,Equi.map liu_b.drop Prod.fst,
   Equi.map liu_a.drop Prod.fst,Equi.map liu_c Prod.fst⟩

theorem fu_pointwise (t : Tree) (h : t.legal) : t.X 1 = t.X 7 :=
  (breadth_recovery t h).2.2.symm
theorem fu : Plain (one 1) (one 7) := by
  apply by_involution _ _ (fun _ t => t)
  · exact fun n t h e => ⟨h,e,rfl⟩
  · exact fun _ t h _ => fu_pointwise t h

theorem no_mark : ¬ Mark (pair 3 4) (pair 4 3) := by
  intro h
  have e := h 3 {(1,0,1)}
  simp only [pair,Set.mem_singleton_iff,Prod.mk.injEq] at e
  have h' : (pairCount 0 1).card = (pairCount 1 0).card := by
    unfold pairCount
    rw [e]
    congr 1
    ext
    simp only [mem_filter]
    tauto
  rw [three_vertices.1,three_vertices.2] at h'
  contradiction

def Both (f g : Result → α) := ∀ D : Set α,
  (∀ n, finiteLaw n (f ⁻¹' D) = finiteLaw n (g ⁻¹' D)) ∧
  Stop.law (f ⁻¹' D) = Stop.law (g ⁻¹' D)

theorem all_events :
    Both quad quad' ∧ Both (pair 0 5) (pair 5 0) ∧
    Both (pair 3 5) (pair 5 3) ∧ Both (pair 2 5) (pair 5 2) ∧
    Both (pair 3 4) (pair 4 3) ∧ Both (one 1) (one 7) ∧
    Both (one 0) (one 5) ∧ Both (one 2) (one 5) ∧
    Both (one 3) (one 5) ∧ Both (one 3) (one 4) :=
  ⟨dong_one.drop.events,li.drop.events,liu_a.drop.events,liu_b.drop.events,
    liu_c.events,fu.events,five.1.events,five.2.1.events,
    five.2.2.1.events,five.2.2.2.events⟩

end
end P306.Revision.Finite
