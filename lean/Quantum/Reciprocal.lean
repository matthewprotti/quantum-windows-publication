import Quantum.Slot
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}

def flip (m : ℕ) (v : Word K b) : Word K b := fun i => reflect m (v i)

theorem flip_const (m : ℕ) (S : Gate K b) (v : Word K b) :
    flip m (constMat S *ᵥ v) = constMat S *ᵥ flip m v := by
  funext i
  let r : K[X] →+ K[X] := ⟨⟨reflect m, reflect_zero⟩, fun _ _ => reflect_add _ _ _⟩
  change r ((constMat S *ᵥ v) i) = _
  rw [constant_action, constant_action, map_sum]
  exact Finset.sum_congr rfl fun j _ => reflect_C_mul _ _ _

theorem flip_next (p : K[X]) (h : p.natDegree ≤ m) :
    reflect (1+m) p = X * reflect m p := by
  simpa [reflect_one] using reflect_mul (1 : K[X]) p (F := 1) (by simp) h

theorem flip_X (p : K[X]) (h : p.natDegree ≤ m) :
    reflect (1+m) (X * p) = reflect m p := by
  simpa using reflect_mul (X : K[X]) p (F := 1) (by simp) h

theorem commute_delay (S J : Gate K b) (hc : Compatible S J) :
    constMat J * diagonal (delay K) = diagonal (delay K) * constMat J := by
  apply Matrix.ext
  intro i j
  rw [mul_diagonal,diagonal_mul]
  change C (J i j) * delay K j = delay K i * C (J i j)
  by_cases hi : early i <;> by_cases hj : early j
  · simp only [delay, if_pos hi, if_pos hj]; exact mul_comm _ _
  · rw [hc.2.2 i j (by simp [side, hi, hj])]
    simp
  · rw [hc.2.2 i j (by simp [side, hi, hj])]
    simp
  · simp [delay,hi,hj]

/-- No rational-function inversion of X. Reverse each coordinate within a fixed
    degree budget. Upper rows absorb X, and lower rows cancel a common X. -/
theorem reciprocal (S J : Gate K b) (hc : Compatible S J) (a : K) (ha : a ≠ 0)
    (l : Word K b) (hl : l ≠ 0) (hd : ∀ i, (l i).natDegree ≤ m)
    (he : l ᵥ* W S = C a • l) :
    ∃ q : Word K b, q ≠ 0 ∧ (∀ i, (q i).natDegree ≤ m) ∧ W S *ᵥ q = C a⁻¹ • q := by
  let u := constMat J *ᵥ l
  have hu : u ≠ 0 := by
    intro h
    have hi : IsUnit (constMat J) := hc.1.map ((C : K →+* K[X]).mapMatrix)
    exact hl (mulVec_injective_of_isUnit hi (h.trans (mulVec_zero _).symm))
  have dh := const_bound J l hd
  have hp : constMat S * constMat J * (constMat S)ᵀ = constMat J := by
    have h := congrArg (C : K →+* K[X]).mapMatrix hc.2.1
    rw [map_mul, map_mul] at h
    exact h
  have eq : diagonal (delay K) *ᵥ u = C a • (constMat S *ᵥ u) := by
    rw [← mulVec_transpose, W, transpose_mul, diagonal_transpose] at he
    have h := congrArg (constMat S * constMat J).mulVec he
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hp, commute_delay S J hc, mulVec_smul,
      ← mulVec_mulVec, ← mulVec_mulVec] at h
    exact h
  refine ⟨flip m u, ?_, fun i => natDegree_reflect_le.trans (max_le le_rfl (dh i)), ?_⟩
  · intro h
    apply hu
    funext i
    exact reflect_eq_zero_iff.mp (congrFun h i)
  funext i
  have h := congrFun eq i
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
  have h' := congrArg (reflect (1+m)) h
  rw [reflect_C_mul, flip_next _ (const_bound S u dh i)] at h'
  have hcomm : reflect m ((constMat S *ᵥ u) i) = (constMat S *ᵥ flip m u) i :=
    congrFun (flip_const m S u) i
  rw [hcomm] at h'
  have hh : flip m u i = C a * (W S *ᵥ flip m u) i := by
    rw [layer]
    by_cases hi : early i
    · rw [delay, if_pos hi, flip_X _ (dh i)] at h'
      simpa only [delay, if_pos hi, flip] using h'
    · rw [delay, if_neg hi, one_mul, flip_next _ (dh i), mul_left_comm] at h'
      rw [delay, if_neg hi, one_mul]
      exact mul_left_cancel₀ X_ne_zero h'
  rw [Pi.smul_apply, smul_eq_mul, hh, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
end Quantum.Frame
