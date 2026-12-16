import Quantum.Spatial
import Quantum.Brickwork
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}

def reorder (R : Gate K b) := R.submatrix (exchange b) id

theorem row_form (R J : Gate K b) (hj : CellForm J) (hs : Rᵀ * J * R = J) :
    Compatible (reorder R) J := by
  have u : IsUnit J := ⟨⟨J,-J,by rw [Matrix.mul_neg,hj.1,neg_neg],
      by rw [Matrix.neg_mul,hj.1,neg_neg]⟩,rfl⟩
  have hss : Rᵀ*(J*R) = J := by rw [← Matrix.mul_assoc,hs]
  have inv : (-(J*Rᵀ*J))*R = 1 := by
    simp only [Matrix.neg_mul,Matrix.mul_assoc,hss,hj.1,neg_neg]
  have h := mul_eq_one_comm.mp inv
  have e := congrArg (fun M : Gate K b => M * J) h
  simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,hj.1,Matrix.mul_one,
    neg_neg,Matrix.one_mul] at e
  have ef : R * J * Rᵀ = J := by rw [Matrix.mul_assoc]; exact e
  have f : reorder R * J = (R*J).submatrix (exchange b) id := by
    have f := submatrix_mul_equiv R J (exchange b) (Equiv.refl (Slot b)) id
    change reorder R * J.submatrix id id = _ at f
    rw [submatrix_id_id] at f
    exact f
  refine ⟨u,?_,hj.2.2⟩
  rw [f, reorder, transpose_submatrix]
  exact (submatrix_mul_equiv (R*J) Rᵀ (exchange b) (Equiv.refl (Slot b)) (exchange b)).trans
    (by rw [ef]; exact hj.2.1)

theorem single_input {x : Slot b → K} (hi : ∀ i, early i → x i = 0) (hn : x ≠ 0) :
    ∃ y : Fin b → K, y ≠ 0 ∧ Fin.append (0 : Fin b → K) y = x := by
  let y : Fin b → K := fun i => x (Fin.natAdd b i)
  have e : Fin.append (0 : Fin b → K) y = x := by
    funext i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left,hi (Fin.castAdd b i) i.isLt]; rfl
    | right i => rw [Fin.append_right]
  refine ⟨y,?_,e⟩
  intro h
  apply hn
  rw [← e,h]
  funext i
  cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,Pi.zero_apply]

theorem lower_left (R : Gate K b) (hp : Perfect R) : Lower (reorder R) := by
  intro x hi ho
  by_contra hn
  obtain ⟨y,hy,e⟩ := single_input hi hn
  apply (hp 0 y (.inl ⟨rfl,hy⟩)).1
  funext i
  rw [e]
  have h := ho (Fin.natAdd b i) (by simp [early])
  change (R *ᵥ x) (exchange b (Fin.natAdd b i)) = 0 at h
  simpa only [exchange,Fin.append_right,Pi.zero_apply] using h

theorem lower_right (R : Gate K b) (hp : Perfect R) : Lower (reflected (reorder R)) := by
  intro x hi ho
  by_contra hn
  obtain ⟨y,hy,e⟩ := single_input hi hn
  apply (hp y 0 (.inr ⟨rfl,hy⟩)).2
  funext i
  have xflip : ∀ j, x (exchange b j) = Fin.append y (0 : Fin b → K) j := by
    intro j
    rw [← e]
    cases j using Fin.addCases <;> simp only [exchange,Fin.append_right,Fin.append_left]
  have h := ho (Fin.natAdd b i) (by simp [early])
  change (R *ᵥ Fin.append y 0) (Fin.natAdd b i) = 0
  refine Eq.trans ?_ h
  simp only [mulVec,dotProduct]
  rw [← Equiv.sum_comp (swapEquiv b) (fun j => reflected (reorder R) (Fin.natAdd b i) j * x j)]
  apply Finset.sum_congr rfl
  intro j _
  change _ = R (exchange b (exchange b (Fin.natAdd b i))) (exchange b (exchange b j)) * x (exchange b j)
  rw [exchange_twice,exchange_twice,xflip]

theorem physical_layer (R : Gate K b) (n : ℕ) (q : Chain K b) :
    physicalLayer R n q = applyLayer (reorder R) n q := by
  funext z i
  rw [physicalLayer,applyLayer]
  split <;> simp only [mulVec,dotProduct,reorder,submatrix_apply,exchange,Fin.append_right,
    Fin.append_left,id_eq]

theorem evolution (R : Gate K b) (q : Chain K b) (n : ℕ) :
    evolve R q n = circuit (reorder R) q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evolve,circuit,ih,physical_layer]

theorem returns_iff (R : Gate K b) (k : ℕ) (j : ℤ) (q : Chain K b) :
    physicalReturn R k j q ↔ Returns (reorder R) k j q := by
  simp only [physicalReturn,Returns,evolution]

/-- The homogeneous two-layer width bound in ordinary input and output order. -/
theorem physical_width (R J : Gate K (2*m)) {k : ℕ} {j : ℤ} (q : Chain K (2*m))
    (hj : CellForm J) (hs : Rᵀ * J * R = J) (hp : Perfect R)
    (hk : 0 < k) (hq : q ≠ 0) (hb : Bounded q) (h : physicalReturn R k j q) :
    |j| = (k : ℤ) ∧ ∃ r : Chain K (2*m), r ≠ 0 ∧ Within (2*m+1) r ∧ physicalReturn R k j r := by
  obtain ⟨ht,r,hr,hw,hg⟩ := chain_width (reorder R) J q hk hq hb (row_form R J hj hs)
    (lower_left R hp) (lower_right R hp) ((returns_iff R k j q).mp h)
  exact ⟨ht,r,hr,hw,(returns_iff R k j r).mpr hg⟩
end Quantum.Frame
