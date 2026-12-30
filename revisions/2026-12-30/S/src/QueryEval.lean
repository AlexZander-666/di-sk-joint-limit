import QueryKernel

namespace P306.Query
open Q2

/-- Unmarked and marked mass, each indexed by root sign (+,−). -/
abbrev solution (α : Type) := (α × α) × (α × α)

def base : solution Q2 := ((tau - chainMass, tau), (1, 1))

def geom (t : Option ℕ) : Q2 :=
  match t with
  | none => 1 / (1 - rho)
  | some n => rho.pow n

def zeroOK (t : Option ℕ) : Bool := decide (t = none ∨ t = some 0)

/-- Closed sum for a negative root with two possibly empty positive chains. -/
def twoChains (q : request) : Q2 :=
  if zeroOK (q 0) && zeroOK (q 1) && zeroOK (q 6) && zeroOK (q 7) then
    let i := q 2
    let j := q 3
    match (q 4).or (q 5) with
    | none => rho * geom i * geom j
    | some t =>
      if (q 4 = none ∨ q 4 = some t) ∧ (q 5 = none ∨ q 5 = some t) then
        let ways : ℕ :=
          match i, j with
          | none, none => t + 1
          | some a, none | none, some a => if a ≤ t then 1 else 0
          | some a, some b => if a + b = t then 1 else 0
        (⟨ways, 0⟩ : Q2) * rho.pow (1+t)
      else 0
  else 0

def chainWeight (h n : ℕ) : Q2 :=
  if n = h then rho.pow h / (1 - rho) else rho.pow n

def chains (h : ℕ) := (List.range (h+1)).map Kind.chain

/-- Non-chain pairs. For positive parents the only permitted right chain is empty. -/
def branches (s : Bool) (h : ℕ) : List (Kind × Kind) :=
  let left := [Kind.mixed true, Kind.mixed false]
  let right := Kind.mixed (!s) :: (if s then [.chain 0] else chains h)
  (left.flatMap fun l ↦ right.map (fun r ↦ (l,r))) ++
    ((chains h).map fun l ↦ (l, Kind.mixed (!s)))

theorem branches_length (s : Bool) (h : ℕ) :
    (branches s h).length = if s then h + 5 else 3*h + 5 := by
  cases s <;> simp [branches, chains]
  omega

def signed {α : Type} (z : solution α) (b : Bool) : α × α :=
  if b then (z.1.1, z.2.1) else (z.1.2, z.2.2)

section
variable {α : Type} [Zero α] [Mul α] [Add α]

def weight (f : Q2 → α) (known : request → solution α) (h : ℕ) (q : request) :
    Kind → α × α
  | .chain n => (f (chainWeight h n), 0)
  | .mixed b => signed (known q) b

def product (r : α) (x y : α × α) : α × α :=
  (r * (x.1 * y.1), r * (x.1 * y.2 + x.2 * y.1))

def lowerTerm (f : Q2 → α) (known : request → solution α) (q : request)
    (s : Bool) (u : Kind × Kind) : α × α :=
  let p := planOf s u.1 u.2
  let l := child p q false
  let r := child p q true
  if enabled p q ∧ l ≠ q ∧ r ≠ q then
    product (f rho) (weight f known (height q) l u.1) (weight f known (height q) r u.2)
  else (0, 0)

def addMass (a b : α × α) : α × α := (a.1+b.1, a.2+b.2)

def lowerSum (f : Q2 → α) (known : request → solution α) (q : request)
    (s : Bool) (us : List (Kind × Kind)) : α × α :=
  us.foldr (fun u z ↦ addMass (lowerTerm f known q s u) z)
    (if s then (0,0) else (f (twoChains q), 0))

def rhs (f : Q2 → α) (known : request → solution α) (q : request) : solution α :=
  let plus := lowerSum f known q true (branches true (height q))
  let minus := lowerSum f known q false (branches false (height q))
  ((plus.1, minus.1), (plus.2, minus.2))

end

def solveAt (q : request) (b : solution Q2) : solution Q2 :=
  (K₀ q).solveDual (K₁ q) b.1 b.2

/-- Rank bounds the recursive descent. At zero fuel the active query is necessarily free. -/
def evalFuel : ℕ → request → solution Q2
  | 0, _ => base
  | n+1, q => if q = free then base else solveAt q (rhs id (evalFuel n) q)

def evaluate (q : request) := evalFuel (rank q) q
def probability (q : request) := average (evaluate q).2
def interval (q : request) (ε : ℚ) := (probability q).bounds ε

end P306.Query
