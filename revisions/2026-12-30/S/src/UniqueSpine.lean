import Cylinder
namespace P306.Revision.Spine
open P306.Tree Filter
noncomputable section

def frames : ℕ → Sign → Ω → List Frame
  | 0,_,_ => []
  | n+1,i,w =>
    let s := (hd i w).val
    s.path ++ frames n (some s.label) (tl w)

theorem frames_length (n : ℕ) (i : Sign) (w : Ω) : n ≤ (frames n i w).length := by
  induction n generalizing i w with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let s := (hd i w).val
    have h := List.length_pos_iff.mpr (nonempty_path s)
    simpa only [frames,List.length_append] using Nat.add_le_add h (ih (some s.label) (tl w))
      |>.trans' (by omega : n + 1 ≤ 1 + n)

theorem frames_extend (k m : ℕ) (i : Sign) (w : Ω) :
    ∃ fs, frames (k+m) i w = frames k i w ++ fs := by
  induction k generalizing i w with
  | zero => exact ⟨frames m i w,by simp [frames]⟩
  | succ k ih =>
    obtain ⟨fs,e⟩ := ih (some (hd i w).val.label) (tl w)
    exact ⟨fs,by simp [Nat.succ_add,frames,e]⟩

theorem tree_frames (n : ℕ) (i : Sign) (w : Ω) :
    ∃ t, tree n i w = plug (frames n i w) t := by
  induction n generalizing i w with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨t,h⟩ := ih (some (hd i w).val.label) (tl w)
    exact ⟨t,by simp [tree,frames,h,plug_append]⟩

def sub : List Bool → Tree → Tree
  | [],t => t
  | _::_,nil => nil
  | d::ds,node _ l r => sub ds (if d then r else l)

theorem sub_le (a : List Bool) (t : Tree) : (sub a t).count ≤ t.count := by
  induction a generalizing t with
  | nil => exact le_rfl
  | cons d ds ih =>
    cases t with
    | nil => exact le_rfl
    | node b l r =>
      have := ih l
      have := ih r
      cases d <;> simp [sub,count] <;> omega

theorem cap_le (n : ℕ) (t : Tree) : (cap n t).count ≤ t.count := by
  induction n generalizing t with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases t with
    | nil => exact le_rfl
    | node b l r => simp only [cap,count]; have := ih l; have := ih r; omega

theorem cap_lower (n : ℕ) (fs : List Frame) (t : Tree) (h : n ≤ fs.length) :
    n ≤ (cap n (plug fs t)).count := by
  induction n generalizing fs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases fs with
    | nil => simp at h
    | cons f fs =>
      have := ih fs (by simpa using h)
      cases d : f.dir <;> simp [plug,Frame.put,d,cap,count] <;> omega

theorem follow (fs : List Frame) (t : Tree) (m : ℕ) :
    sub (fs.map Frame.dir) (cap (fs.length + m) (plug fs t)) = cap m t := by
  induction fs with
  | nil => simp [sub,plug]
  | cons f fs ih =>
    cases d : f.dir <;> simp [plug,Frame.put,d,cap,sub,Nat.succ_add,ih]

theorem off_path (fs : List Frame) (a : List Bool) (t : Tree) (m : ℕ)
    (h : a.length = fs.length) (he : a ≠ fs.map Frame.dir) :
    (sub a (cap (fs.length + m) (plug fs t))).count ≤ cost fs := by
  induction fs generalizing a with
  | nil => simp_all
  | cons f fs ih =>
    cases a with
    | nil => simp at h
    | cons d ds =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      by_cases e : d = f.dir
      · subst d
        have hh := ih ds h (by simpa using he)
        cases hd : f.dir <;> simp [Nat.succ_add,sub,cap,plug,Frame.put,hd,cost] <;> omega
      · have hh := (sub_le ds (cap (fs.length + m) f.side)).trans (cap_le _ _)
        cases d <;> cases hd : f.dir <;> simp [hd] at e <;>
          simp [Nat.succ_add,sub,cap,plug,Frame.put,hd,cost] <;> omega

/-- Descendants are unboundedly numerous along arbitrarily deep truncations. -/
def infiniteBelow (i : Sign) (w : Ω) (a : List Bool) :=
  ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, M ≤ (sub a (view n i w)).count

theorem unique_ray (i : Sign) (w : Ω) (d : ℕ) :
    ∃! a : List Bool, a.length = d ∧ infiniteBelow i w a := by
  let fs := (frames d i w).take d
  have len : fs.length = d := by simp [fs, Nat.min_eq_left (frames_length d i w)]
  have step (m : ℕ) : ∃ gs t, m ≤ List.length gs ∧
      view (d+m) i w = cap (fs.length+m) (plug fs (plug gs t)) := by
    obtain ⟨r,hr⟩ := frames_extend d m i w
    obtain ⟨t,ht⟩ := tree_frames (d+m) i w
    let gs := (frames d i w).drop d ++ r
    have eq : frames (d+m) i w = fs ++ gs := by
      simp [hr,fs,gs,← List.append_assoc]
    have hl := frames_length (d+m) i w
    rw [eq,List.length_append,len] at hl
    refine ⟨gs,t,by omega,?_⟩
    rw [view,ht,eq,plug_append,len]
  refine ⟨fs.map Frame.dir,⟨by simp [len],?_⟩,?_⟩
  · intro M
    filter_upwards [eventually_ge_atTop (d+M)] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
    obtain ⟨gs,t,hg,he⟩ := step m
    rw [he,follow]
    exact le_trans (by omega : M ≤ m) (cap_lower m _ t hg)
  · rintro a ⟨ha,h⟩
    by_contra e
    obtain ⟨n,hn,hn'⟩ := ((h (cost fs + 1)).and (eventually_ge_atTop d)).exists
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn'
    obtain ⟨gs,t,_,he⟩ := step m
    rw [he] at hn
    have := off_path fs a (plug gs t) m (ha.trans len.symm) e
    omega
end
end P306.Revision.Spine
