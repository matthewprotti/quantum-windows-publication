import Quantum.Pivot

open Matrix Polynomial
namespace Quantum
variable {K : Type*} [Field K] {N d B : ℕ} (H : Matrix (Fin N) (Fin N) K[X])
  (r c : Fin (d+1) ↪ Fin N)

/-- Cramer's rule applied to *every* column, including those outside the border. -/
theorem leftRows (h : nextVanish H d) (i : Fin (d+1)) :
    (H.submatrix r c).adjugate i ᵥ* (H.submatrix r id) = 0 := by
  funext j
  change ((H.submatrix r c).adjugate *ᵥ (fun k => H (r k) j)) i = 0
  rw [← cramer_eq_adjugate_mulVec, cramer_apply]
  have e : (H.submatrix r c).updateCol i (fun k => H (r k) j) =
      H.submatrix r (Function.update (⇑c) i j) := by
    ext a b
    by_cases hb : b = i <;> simp [hb]
  rw [e]
  exact h _ _

theorem rightCols (h : nextVanish H d) (j : Fin (d+1)) :
    (H.submatrix id c) *ᵥ (H.submatrix r c).adjugate.col j = 0 := by
  have ht : nextVanish Hᵀ d := by
    intro a b
    rw [← transpose_submatrix, det_transpose, h b a]
  have hj := leftRows Hᵀ c r ht j
  rw [← transpose_submatrix, ← adjugate_transpose, ← transpose_submatrix,
    vecMul_transpose] at hj
  exact hj

theorem borderDegree (hb : minorBound H d B) (i j : Fin (d+1)) :
    ((H.submatrix r c).adjugate i j).natDegree ≤ B := by
  rw [adjugate_fin_succ_eq_det_submatrix, submatrix_submatrix]
  apply natDegree_mul_le.trans
  rw [natDegree_pow, natDegree_neg, natDegree_one, mul_zero, zero_add]
  exact hb (j.succAboveEmb.trans r) (i.succAboveEmb.trans c)

theorem borderNonzero
    (hp : (H.submatrix (r ∘ Fin.succ) (c ∘ Fin.succ)).det ≠ 0) :
    (H.submatrix r c).adjugate 0 0 ≠ 0 := by
  simpa [adjugate_fin_succ_eq_det_submatrix, submatrix_submatrix, Fin.succAbove_zero]

/-- On these columns the first coordinate determines the entire nullvector. -/
theorem determined
    (hp : (H.submatrix (r ∘ Fin.succ) (c ∘ Fin.succ)).det ≠ 0)
    (x : Fin (d+1) → K[X]) (hx : H.submatrix id c *ᵥ x = 0) (h0 : x 0 = 0) : x = 0 := by
  have ht : (x ∘ Fin.succ) = 0 := by
    apply mulVec_injective_of_det_ne_zero hp
    rw [mulVec_zero]
    funext i
    have hi := congrFun hx (r i.succ)
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, h0, mul_zero, zero_add,
      Pi.zero_apply, submatrix_apply, id_eq] at hi
    exact hi
  funext j
  refine Fin.cases h0 (fun k => ?_) j
  exact congrFun ht k
end Quantum
