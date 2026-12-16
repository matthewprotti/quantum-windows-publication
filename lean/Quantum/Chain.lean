import Quantum.Frame
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}

abbrev Chain (K : Type*) (b : ℕ) := ℤ → Fin b → K
def bond (q : Chain K b) (z : ℤ) : Slot b → K := Fin.append (q z) (q (z+1))
/-- S stores the gate with right output first. Even layers act on (0,1), (2,3), ...
    and odd layers on (1,2), (3,4), ... over the entire integer line. -/
def applyLayer (S : Gate K b) (n : ℕ) (q : Chain K b) : Chain K b := fun z i =>
  if (z + n) % 2 = 0 then (S *ᵥ bond q z) (Fin.natAdd b i)
  else (S *ᵥ bond q (z-1)) (Fin.castAdd b i)

def circuit (S : Gate K b) (q : Chain K b) : ℕ → Chain K b
  | 0 => q
  | n+1 => applyLayer S n (circuit S q n)

def Bounded (q : Chain K b) : Prop :=
  ∃ a z : ℤ, ∀ i, q i ≠ 0 → a ≤ i ∧ i ≤ z

def Within (w : ℕ) (q : Chain K b) : Prop :=
  ∃ a : ℤ, ∀ i, q i ≠ 0 → a ≤ i ∧ i < a + (w : ℤ)

def Returns (S : Gate K b) (k : ℕ) (j : ℤ) (q : Chain K b) : Prop :=
  ∀ z, circuit S q (2*k) z = q (z-2*j)

def exchange (b : ℕ) : Slot b → Slot b := Fin.append (Fin.natAdd b) (Fin.castAdd b)
def reflected (S : Gate K b) : Gate K b := S.submatrix (exchange b) (exchange b)
def mirror (q : Chain K b) : Chain K b := fun z => q (1-z)

def ChainBound {m : ℕ} (S J : Gate K (2*m)) (k : ℕ) (j : ℤ) (q : Chain K (2*m)) : Prop :=
  0 < k → q ≠ 0 → Bounded q → Compatible S J → Lower S → Lower (reflected S) →
    Returns S k j q → |j| = (k : ℤ) ∧
      ∃ r : Chain K (2*m), r ≠ 0 ∧ Within (2*m+1) r ∧ Returns S k j r

end Quantum.Frame
