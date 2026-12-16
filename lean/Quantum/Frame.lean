import Quantum.Degree
import Mathlib.Algebra.Polynomial.Reverse

/- A cell contains two sites, each with b label coordinates.
   The first b coordinates (upper) are the right outputs of the previous bond.
   The remaining b (lower) are the left outputs of the present bond.
   For R = [[A,B],[C,D]], the row-reordered S below is [[C,D],[A,B]]. -/
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b : ℕ}
abbrev Slot (b : ℕ) := Fin (b+b)
abbrev Gate (K : Type*) (b : ℕ) := Matrix (Slot b) (Slot b) K
abbrev Word (K : Type*) [Field K] (b : ℕ) := Slot b → K[X]
def early {b : ℕ} (i : Slot b) : Prop := i.val < b
instance {b : ℕ} (i : Slot b) : Decidable (early i) := Nat.decLt _ _
def side (i : Slot b) : ℕ := if early i then 0 else 1
def pos (i : Slot b) (j : ℕ) : ℕ := 2*j + side i
def delay (K : Type*) [Field K] (i : Slot b) : K[X] := if early i then X else 1
def constMat (S : Gate K b) : Gate K[X] b := (C : K →+* K[X]).mapMatrix S
def W (S : Gate K b) : Gate K[X] b := Matrix.diagonal (delay K) * constMat S
def pencil (S : Gate K b) (a : K) : Gate K[X] b := W S - C a • (1 : Gate K[X] b)

/-- In the circuit application J is the inverse of the cell symplectic form. -/
def Compatible (S J : Gate K b) : Prop :=
  IsUnit J ∧ S * J * Sᵀ = J ∧ ∀ i j, side i ≠ side j → J i j = 0

/-- Injectivity of the bottom right block, over the base field only. -/
def Lower (S : Gate K b) : Prop :=
  ∀ x : Slot b → K, (∀ i, early i → x i = 0) →
    (∀ i, ¬ early i → (S *ᵥ x) i = 0) → x = 0

/-- Coordinates are oriented with the apparent displacement to the left.
    k counts two-layer periods, t counts cells, X shifts a cell to the right.
    This is the cleared equation X^t W^(2k) v = X^k v. -/
def Travels (S : Gate K b) (k t : ℕ) (v : Word K b) : Prop :=
  (X : K[X]) ^ t • ((W S ^ (2*k)) *ᵥ v) = (X : K[X]) ^ k • v

def Fits (m : ℕ) (q : Word K b) : Prop :=
  ∀ i j, (q i).coeff j ≠ 0 → 1 ≤ pos i j ∧ pos i j ≤ 2*m+1

def OrientedBound {m : ℕ} (S J : Gate K (2*m)) (k t : ℕ) (v : Word K (2*m)) : Prop :=
  0 < k → v ≠ 0 → Compatible S J → Lower S → Travels S k t v →
  t = k ∧ ∃ q : Word K (2*m), q ≠ 0 ∧ Fits m q ∧ (W S ^ (2*k)) *ᵥ q = q
end Quantum.Frame
