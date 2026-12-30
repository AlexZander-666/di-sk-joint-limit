import Neighborhood

namespace P306.Revision
open P306.Tree
noncomputable section

inductive Plane
  | leaf
  | unary (t : Plane)
  | binary (l r : Plane)
  deriving DecidableEq

def plane : Tree → Option Plane
  | nil => none
  | node _ l r =>
    match plane l, plane r with
    | none, none => some .leaf
    | some p, none | none, some p => some (.unary p)
    | some p, some q => some (.binary p q)

def choices : Plane → Type
  | .leaf => Unit
  | .unary t => Option Bool × choices t
  | .binary l r => Bool × choices l × choices r

def decorate (b : Bool) : (p : Plane) → choices p → Tree
  | .leaf,_ => node b nil nil
  | .unary t,d =>
    match d.1 with
    | none => node b nil (decorate (!b) t d.2)
    | some c => node b (decorate c t d.2) nil
  | .binary l r,d => node b (decorate d.1 l d.2.1) (decorate (!b) r d.2.2)

def planeWeight : Plane → ℕ
  | .leaf => 1
  | .unary t => 3 * planeWeight t
  | .binary l r => 2 * (planeWeight l * planeWeight r)

theorem choices_card (t : Plane) : ∃ f : Fintype (choices t), @Fintype.card _ f = planeWeight t := by
  induction t with
  | leaf => simp only [choices,planeWeight]; exact ⟨inferInstance,by simp⟩
  | unary t ih =>
    obtain ⟨f,h⟩ := ih
    rw [choices,planeWeight]
    exact ⟨inferInstance,by simp [h]⟩
  | binary l r ih ig =>
    obtain ⟨f,h⟩ := ih
    obtain ⟨g,j⟩ := ig
    rw [choices,planeWeight]
    exact ⟨inferInstance,by simp [h,j]⟩

theorem dec_root (b : Bool) (p : Plane) (d : choices p) :
    (decorate b p d).rootIs b := by
  cases p with
  | leaf => rfl
  | unary t => rw [decorate]; split <;> rfl
  | binary => rfl

theorem dec_right (b : Bool) (p : Plane) (d : choices p) :
    (decorate (!b) p d).accepts b := by
  have h := dec_root (!b) p d
  cases e : decorate (!b) p d <;> rw [e] at h <;> simp_all [rootIs,accepts]

theorem dec_valid (b : Bool) (p : Plane) (d : choices p) :
    (decorate b p d).legal ∧ plane (decorate b p d) = some p := by
  induction p generalizing b with
  | leaf => simp [decorate,legal,accepts,plane]
  | unary t ih =>
    rw [decorate]
    split
    · simp [plane,legal,dec_right,ih]
    · simp [plane,legal,accepts,ih]
  | binary l r ih ig => simp [decorate,plane,legal,dec_right,ih,ig]

theorem dec_unique (p : Plane) {b c : Bool} (d e : choices p)
    (he : decorate b p d = decorate c p e) : b = c ∧ d = e := by
  induction p generalizing b c with
  | leaf =>
    rw [decorate,decorate,node.injEq] at he
    exact ⟨he.1,Subsingleton.elim (α:=Unit) d e⟩
  | unary t ih =>
    change Option Bool × choices t at d e
    obtain ⟨s,u⟩ := d
    obtain ⟨w,v⟩ := e
    cases s <;> cases w <;> simp only [decorate,node.injEq] at he ⊢
    · exact ⟨he.1,Prod.ext rfl (ih _ _ he.2.2).2⟩
    · have h := dec_root (!b) t u
      rw [he.2.2] at h
      contradiction
    · have h := dec_root (!c) t v
      rw [← he.2.2] at h
      contradiction
    · have h := ih _ _ he.2.1
      exact ⟨he.1,Prod.ext (congrArg some h.1) h.2⟩
  | binary l r ih ig =>
    simp only [decorate,node.injEq] at he
    have h := ih _ _ he.2.1
    have g := ig _ _ he.2.2
    exact ⟨he.1,Prod.ext h.1 (Prod.ext h.2 g.2)⟩

theorem represent (b : Bool) (t : Tree) (ht : t.legal) (hr : t.rootIs b) :
    ∃ p, ∃ d : choices p, decorate b p d = t := by
  induction t generalizing b with
  | nil => contradiction
  | node s l r ih ig =>
    change s = b at hr
    subst s
    obtain ⟨hl,hg,hb⟩ := ht
    have right (h : r ≠ nil) : ∃ q, ∃ e : choices q, decorate (!b) q e = r := by
      apply ig _ hg
      cases r with
      | nil => contradiction
      | node c u v => cases b <;> cases c <;> simp_all [accepts,rootIs]
    by_cases le : l = nil
    · subst l
      by_cases re : r = nil
      · subst r; exact ⟨.leaf,(),rfl⟩
      · obtain ⟨q,e,he⟩ := right re
        exact ⟨.unary q,(none,e),by simp [decorate,he]⟩
    · have left : ∃ c, l.rootIs c := by cases l; contradiction; exact ⟨_,rfl⟩
      obtain ⟨c,hc⟩ := left
      obtain ⟨p,d,hd⟩ := ih c hl hc
      by_cases re : r = nil
      · subst r
        exact ⟨.unary p,(some c,d),by simp [decorate,hd]⟩
      · obtain ⟨q,e,he⟩ := right re
        exact ⟨.binary p q,(c,d,e),by simp [decorate,hd,he]⟩

theorem decoration_count (b : Bool) (p : Plane) :
    Nat.card {t : Tree // t.legal ∧ t.rootIs b ∧ plane t = some p} = planeWeight p := by
  let f : choices p → {t : Tree // t.legal ∧ t.rootIs b ∧ plane t = some p} :=
    fun d => ⟨decorate b p d,(dec_valid _ _ _).1,dec_root _ _ _,(dec_valid _ _ _).2⟩
  have hb : Function.Bijective f := by
    constructor
    · exact fun d e h => (dec_unique _ d e (congrArg Subtype.val h)).2
    · rintro ⟨t,ht,hr,hp⟩
      obtain ⟨q,d,rfl⟩ := represent b t ht hr
      rw [(dec_valid b q d).2] at hp
      cases hp
      exact ⟨d,rfl⟩
  obtain ⟨i,hi⟩ := choices_card p
  rw [← Nat.card_congr (Equiv.ofBijective f hb), Nat.card_eq_fintype_card,hi]

local notation "ρ" => (3 - 2 * Real.sqrt 2)
local notation "τ" => (1 / Real.sqrt 2)
def phi (z : ℝ) := 1 + 3*z + 2*z^2
def omegaPlane : ℕ → ℝ
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | _ => 0

def offspring (k : ℕ) := omegaPlane k * τ ^ k / phi τ

theorem critical_plane :
    τ * (3 + 4 * τ) = phi τ ∧ ρ = τ / phi τ ∧
    offspring 0 + offspring 1 + offspring 2 = 1 ∧
    offspring 1 + 2 * offspring 2 = 1 := by
  have ht : 0 < τ := by positivity
  have hφ : 0 < phi τ := by unfold phi; positivity
  have hs : τ ^ 2 = 1/2 := by
    rw [div_pow,one_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h : τ * (3 + 4 * τ) = phi τ := by unfold phi; nlinarith
  refine ⟨h,?_,?_,?_⟩
  · rw [eq_div_iff hφ.ne',← h,mul_left_comm,ratio_normalize,mul_one]
  · rw [offspring,offspring,offspring,← add_div,← add_div,div_eq_iff hφ.ne']
    simp [omegaPlane,phi]
  · rw [offspring,offspring,← mul_div_assoc,← add_div,div_eq_iff hφ.ne',← h]
    simp only [omegaPlane,pow_one,one_mul]
    ring

def perDecoration (k : ℕ) := offspring k / omegaPlane k

theorem local_weights :
    perDecoration 0 = ρ / τ ∧ perDecoration 1 = ρ ∧ perDecoration 2 = ρ * τ := by
  have ht : 0 < τ := by positivity
  have hφ : 0 < phi τ := by unfold phi; positivity
  rw [critical_plane.2.1]
  simp [perDecoration,offspring,omegaPlane]
  all_goals repeat' apply And.intro
  all_goals field_simp
  all_goals first | ring1 | exact Real.sq_sqrt (by norm_num)

def size : Plane → ℕ
  | .leaf => 1
  | .unary t => 1 + size t
  | .binary l r => 1 + size l + size r

theorem dec_size (b : Bool) (p : Plane) (d : choices p) : (decorate b p d).count = size p := by
  induction p generalizing b with
  | leaf => rfl
  | unary t ih => rw [decorate]; split <;> simp [count,ih,size]
  | binary l r ih ig => simp [decorate,count,ih,ig,size]

def ordinary : Plane → ℝ
  | .leaf => perDecoration 0
  | .unary t => perDecoration 1 * ordinary t
  | .binary l r => perDecoration 2 * ordinary l * ordinary r

theorem ordinary_mass (p : Plane) : ordinary p = ρ ^ size p / τ := by
  obtain ⟨h₀,h₁,h₂⟩ := local_weights
  have ht : 0 < τ := by positivity
  induction p with
  | leaf => simp [ordinary,size,h₀]
  | unary t ih => rw [ordinary,size,h₁,ih,pow_add,pow_one,mul_div_assoc]
  | binary l r ih ig =>
    rw [ordinary,size,h₂,ih,ig,pow_add,pow_add,pow_one]
    field_simp

theorem spine_mass (p : Plane) :
    perDecoration 2 * ordinary p = ρ^(1 + size p) ∧ perDecoration 1 = ρ := by
  have ht : 0 < τ := by positivity
  obtain ⟨_,h₁,h₂⟩ := local_weights
  rw [h₂,h₁,ordinary_mass,pow_add,pow_one]
  constructor
  · field_simp
  · rfl

end
end P306.Revision
