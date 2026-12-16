import Quantum.Frame
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}

theorem layer (S : Gate K b) (v : Word K b) (i : Slot b) :
    (W S *ᵥ v) i = delay K i * (constMat S *ᵥ v) i := by
  rw [W, ← mulVec_mulVec, mulVec_diagonal]

theorem constant_action (S : Gate K b) (v : Word K b) (i : Slot b) :
    (constMat S *ᵥ v) i = ∑ j, C (S i j) * v j := rfl

theorem const_bound (S : Gate K b) (v : Word K b) (h : ∀ i, (v i).natDegree ≤ m)
    (i : Slot b) : ((constMat S *ᵥ v) i).natDegree ≤ m := by
  rw [constant_action]
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  simpa using h j

def cost (i : Slot b) : ℕ := if early i then 1 else 0

theorem budget (b : ℕ) : ∑ i : Slot b, cost i = b := by
  rw [Fin.sum_univ_add]
  simp [cost, early]

theorem pencil_cost (S : Gate K b) (a : K) (i j : Slot b) :
    ((pencil S a) i j).natDegree ≤ cost i := by
  rw [pencil, Matrix.sub_apply, W, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    change _ + (C (S i j)).natDegree ≤ _
    by_cases h : early i <;> simp [delay,cost,h]
  · by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem position_bound (v : Word K b) (h : ∀ i, (v i).natDegree ≤ m)
    (hz : ∀ i, early i → (v i).coeff 0 = 0) : Fits m v := by
  intro i j hn
  have le := (le_natDegree_of_ne_zero hn).trans (h i)
  unfold pos side
  split
  · next hi =>
      have hj : j ≠ 0 := by intro hj; subst j; exact hn (hz i hi)
      omega
  · omega

theorem upper_zero (S : Gate K b) (v : Word K b) (a : K) (ha : a ≠ 0)
    (h : W S *ᵥ v = C a • v) (i : Slot b) (hi : early i) : (v i).coeff 0 = 0 := by
  have he := congrArg (fun q : Word K b => (q i).coeff 0) h
  simp [layer, delay, hi, ha, eq_comm] at he
  exact he.symm

end Quantum.Frame
