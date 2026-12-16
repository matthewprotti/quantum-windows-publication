import Quantum.Defs
open Matrix Polynomial
namespace Quantum
variable {K : Type*} [Field K] {b r : ℕ}
variable (C : Matrix (Fin b) (Fin b) K) (L : Matrix (Fin r) (Fin b) K)

def Observability : Prop :=
  ∀ w : Fin b → K, (∀ j : ℕ, j < b → L *ᵥ ((C ^ j) *ᵥ w) = 0) →
    ∀ j : ℕ, L *ᵥ ((C ^ j) *ᵥ w) = 0

def Invariance : Prop :=
  ∀ w ∈ stable C L, C *ᵥ w ∈ stable C L

def Restriction : Prop :=
  IsUnit C → ∀ h : Invariance C L,
    Function.Bijective (C.mulVecLin.restrict (p := stable C L) h)

def MaximalMinor {N : ℕ} (H : Matrix (Fin N) (Fin N) K[X]) (d B : ℕ) : Prop :=
  d < N → (H.map (algebraMap K[X] (FractionRing K[X]))).rank = d →
    minorBound H d B → shortPair H B
end Quantum
