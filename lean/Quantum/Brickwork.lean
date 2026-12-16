import Quantum.Chain
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}

/-- R is in the usual physical row order (left, right).
    Each output of a one-site input must be nonzero. For square blocks
    over a field this is exactly injectivity of each of A, B, C, D. -/
def Perfect (R : Gate K b) : Prop :=
  ∀ x y : Fin b → K, (x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0) →
    (fun i => (R *ᵥ Fin.append x y) (Fin.castAdd b i)) ≠ 0 ∧
    (fun i => (R *ᵥ Fin.append x y) (Fin.natAdd b i)) ≠ 0

/-- The only properties of diag(J_site,J_site) used by the argument. -/
def CellForm (J : Gate K b) : Prop :=
  J * J = -1 ∧ reflected J = J ∧ ∀ i j, side i ≠ side j → J i j = 0

def physicalLayer (R : Gate K b) (n : ℕ) (q : Chain K b) : Chain K b := fun z i =>
  if (z + n) % 2 = 0 then (R *ᵥ bond q z) (Fin.castAdd b i)
  else (R *ᵥ bond q (z-1)) (Fin.natAdd b i)

def evolve (R : Gate K b) (q : Chain K b) : ℕ → Chain K b
  | 0 => q
  | n+1 => physicalLayer R n (evolve R q n)

def physicalReturn (R : Gate K b) (k : ℕ) (j : ℤ) (q : Chain K b) : Prop :=
  ∀ z, evolve R q (2*k) z = q (z-2*j)

/-- Target of the physical-label development. Bounded and Within both measure
    interval support on physical (integer) sites, including gaps. -/
def PhysicalBound {m : ℕ} (R J : Gate K (2*m)) (k : ℕ) (j : ℤ) (q : Chain K (2*m)) : Prop :=
  CellForm J → Rᵀ * J * R = J → Perfect R → 0 < k → q ≠ 0 → Bounded q →
  physicalReturn R k j q → |j| = (k : ℤ) ∧
    ∃ r : Chain K (2*m), r ≠ 0 ∧ Within (2*m+1) r ∧ physicalReturn R k j r
end Quantum.Frame
