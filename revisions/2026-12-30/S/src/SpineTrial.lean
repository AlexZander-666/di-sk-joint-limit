import LawBridge

namespace P306.Revision.Spine
open P306.Tree MeasureTheory
open scoped Classical
noncomputable section

/-- The names left and right indicate the child on the spine.
The Bool in both binary cases is the left child's sign. -/
inductive Trial (b : Bool) where
  | alone (slot : Option Bool)
  | left (c : Bool) (u : Side (!b))
  | right (c : Bool) (u : Side c)

variable {b : Bool}
theorem side_data (u : Side b) :
    u.2.val.legal ∧ u.2.val.count = u.1 ∧ u.2.val.rootIs b ∧ u.2.val ≠ nil := by
  obtain ⟨⟨hl,hc⟩,hr⟩ := mem_roots.mp u.2.property
  exact ⟨hl,hc,hr,fun e => by rw [e] at hr; exact hr⟩

theorem side_inj (u v : Side b) (h : u.2.val = v.2.val) : u = v := by
  have e := (side_data u).2.1.symm.trans ((congrArg Tree.count h).trans (side_data v).2.1)
  rcases u with ⟨n,u⟩
  rcases v with ⟨k,v⟩
  change n = k at e
  subst k
  exact congrArg (Sigma.mk n) (Subtype.ext h)

theorem forced_right (u : Side (!b)) : u.2.val.accepts b := by
  have h := (side_data u).2.2.1
  cases e : u.2.val <;> rw [e] at h <;> simp_all [rootIs,accepts]

def outcome : Trial b → Move b
  | .alone none => ⟨true,nil,!b,trivial,by simp⟩
  | .alone (some c) => ⟨false,nil,c,trivial,by simp [accepts]⟩
  | .left c u => ⟨false,u.2.val,c,(side_data _).1,forced_right u⟩
  | .right _ u => ⟨true,u.2.val,!b,(side_data _).1,by simp⟩

theorem trial_inj (b : Bool) : Function.Injective (outcome (b:=b)) := by
  intro x y h
  have hd := congrArg Move.dir h
  have hs := congrArg Move.side h
  have hn := congrArg Move.next h
  have non (c : Bool) (u : Side c) := (side_data u).2.2.2
  cases x with
  | alone z =>
    cases y with
    | alone t => cases z <;> cases t <;> simp only [outcome] at hd hn <;> first | rfl | contradiction | exact congrArg _ (congrArg some hn)
    | left c u => exact (non _ u (by cases z <;> exact hs.symm)).elim
    | right c u => exact (non _ u (by cases z <;> exact hs.symm)).elim
  | left c u =>
    cases y with
    | alone t => exact (non _ u (by cases t <;> exact hs)).elim
    | left d v =>
      change c = d at hn
      subst d; rw [side_inj u v hs]
    | right => contradiction
  | right c u =>
    cases y with
    | alone t => exact (non _ u (by cases t <;> exact hs)).elim
    | left => contradiction
    | right d v =>
      change u.2.val = v.2.val at hs
      have hc := (side_data u).2.2.1
      have he := (side_data v).2.2.1
      rw [hs] at hc
      have eq : c = d := by
        cases e : v.2.val <;> rw [e] at hc he <;> simp_all [rootIs]
      subst d; rw [side_inj u v hs]

theorem trial_onto (b : Bool) : Function.Surjective (outcome (b:=b)) := by
  rintro ⟨dir,t,c,h,r⟩
  cases dir with
  | false =>
    cases t with
    | nil => exact ⟨.alone (some c),rfl⟩
    | node a l u =>
      have e : a = !b := by cases a <;> cases b <;> simp_all [accepts]
      subst a
      exact ⟨.left c ⟨_,_,mem_roots.mpr ⟨⟨h,rfl⟩,rfl⟩⟩,rfl⟩
  | true =>
    have e : c = !b := by cases c <;> cases b <;> simp_all
    subst c
    cases t with
    | nil => exact ⟨.alone none,rfl⟩
    | node a l u => exact ⟨.right a ⟨_,_,mem_roots.mpr ⟨⟨h,rfl⟩,rfl⟩⟩,rfl⟩

def drawWeight : Trial b → ℝ
  | .alone _ => (1 * offspring 1 / 1) / 3
  | .left _ u => (2 * offspring 2 / 2) / 2 * sideWeight u
  | .right _ u => (2 * offspring 2 / 2) / 2 * sideWeight u

theorem trial_match (x : Trial b) : drawWeight x = (outcome x).weight 1 := by
  have aux {c : Bool} (u : Side c) :
      (2 * offspring 2 / 2) / 2 * sideWeight u =
        (3 - 2 * Real.sqrt 2) ^ (1 + u.2.val.count) := by
    obtain ⟨p,d,_,e,h⟩ := finite_GW c u
    rw [← h,(side_data _).2.1,← e,show (2:ℝ) * offspring 2 / 2 = offspring 2 by ring]
    exact (spine_mass p).1
  cases x with
  | alone z =>
    cases z <;> simpa [Move.weight,drawWeight,outcome,count,perDecoration,omegaPlane]
      using local_weights.2.1
  | left c u => simpa [Move.weight,drawWeight,outcome] using aux u
  | right c u => simpa [Move.weight,drawWeight,outcome] using aux u

theorem trials_total (b : Bool) : HasSum (drawWeight (b:=b)) 1 := by
  let e := Equiv.ofBijective _ (show Function.Bijective (outcome (b:=b)) from
    ⟨trial_inj b,trial_onto b⟩)
  exact (e.hasSum_iff.mpr (State.wtotal b)).congr_fun trial_match

theorem sampling_law (i : Sign) (ss : List Stop) (p : State) (h : linked i ss p)
    (hn : ¬doneAt p.path) (x : Trial p.label) :
    0 < μ.real (cylinder i ss p) ∧
    μ.real (cylinder i ss (p.push hn (outcome x))) / μ.real (cylinder i ss p) =
      drawWeight x := by
  rw [trial_match]
  exact (after_history i ss p h hn (outcome x)).2

end
end P306.Revision.Spine
