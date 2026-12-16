import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.FieldDivision

open Matrix Polynomial
noncomputable section
namespace Quantum
variable {K : Type*} [Field K] {b r : ℕ}

def stable (C : Matrix (Fin b) (Fin b) K) (L : Matrix (Fin r) (Fin b) K) :
    Submodule K (Fin b → K) :=
  ⨅ j : Fin b, LinearMap.ker (L.mulVecLin.comp (C ^ (j : ℕ)).mulVecLin)

def minorBound {N : ℕ} (H : Matrix (Fin N) (Fin N) K[X]) (d B : ℕ) : Prop :=
  ∀ (i j : Fin d ↪ Fin N), (H.submatrix i j).det.natDegree ≤ B

def shortPair {N : ℕ} (H : Matrix (Fin N) (Fin N) K[X]) (B : ℕ) : Prop :=
  ∃ (u v : Fin N → K[X]) (r s : ℕ), u ≠ 0 ∧ v ≠ 0 ∧ H *ᵥ u = 0 ∧ v ᵥ* H = 0 ∧
    (∀ i, (u i).natDegree ≤ r) ∧ (∀ i, (v i).natDegree ≤ s) ∧ r + s ≤ B
end Quantum
