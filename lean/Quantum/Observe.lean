import Quantum.Defs
open Matrix Polynomial
namespace Quantum
variable {K : Type*} [Field K] {b r : ℕ}
variable (C : Matrix (Fin b) (Fin b) K) (L : Matrix (Fin r) (Fin b) K)

theorem observe (w : Fin b → K) (h : ∀ j : ℕ, j < b → L *ᵥ ((C ^ j) *ᵥ w) = 0)
    (k : ℕ) : L *ᵥ ((C ^ k) *ᵥ w) = 0 := by
  by_cases hb : b = 0
  · subst b
    have hw : w = 0 := Subsingleton.elim _ _
    simp [hw]
  let p := X ^ k %ₘ C.charpoly
  have hp : p.natDegree < b := by
    by_cases hz : p = 0
    · simpa [hz] using Nat.pos_of_ne_zero hb
    have hd : p.degree < C.charpoly.degree :=
      degree_modByMonic_lt _ C.charpoly_monic
    rw [degree_eq_natDegree hz, C.charpoly_degree_eq_dim, Fintype.card_fin] at hd
    exact_mod_cast hd
  rw [C.pow_eq_aeval_mod_charpoly k, aeval_eq_sum_range' hp, sum_mulVec, mulVec_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [smul_mulVec, mulVec_smul, h j (Finset.mem_range.mp hj), smul_zero]

theorem mem_stable (w : Fin b → K) : w ∈ stable C L ↔
    ∀ j : ℕ, j < b → L *ᵥ ((C ^ j) *ᵥ w) = 0 := by
  simp [stable, Submodule.mem_iInf, LinearMap.mem_ker, Fin.forall_iff]

theorem invariant : ∀ w ∈ stable C L, C *ᵥ w ∈ stable C L := by
  intro w hw
  rw [mem_stable] at hw ⊢
  intro j _
  rw [mulVec_mulVec w, ← pow_succ]
  exact observe C L w hw _

theorem restriction_bijective (hc : IsUnit C)
    (h : ∀ w ∈ stable C L, C *ᵥ w ∈ stable C L) :
    Function.Bijective (C.mulVecLin.restrict (p := stable C L) h) := by
  have hinj : Function.Injective (C.mulVecLin.restrict (p := stable C L) h) := by
    intro a b e
    exact Subtype.ext (mulVec_injective_of_isUnit hc (congrArg Subtype.val e))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The first b-1 observations are insufficient even over an arbitrary field. -/
theorem shift_control (K : Type*) [Field K] :
    ∃ (D : Matrix (Fin 2) (Fin 2) K) (F : Matrix (Fin 1) (Fin 2) K) (v : Fin 2 → K),
      F *ᵥ v = 0 ∧ F *ᵥ (D *ᵥ v) ≠ 0 := by
  refine ⟨!![0,1; 0,0], !![1,0], ![0,1], ?_, ?_⟩
  · ext i
    simp [mulVec, dotProduct, Fin.sum_univ_two, Subsingleton.elim i 0]
  · intro h
    have := congrFun h 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at this
end Quantum
