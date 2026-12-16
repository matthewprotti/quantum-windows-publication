import Quantum.Slot
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}

variable {E : Type*} [Field E]

def project (f : K →+ E) (v : Word K b) : Word E b :=
  fun i => ∑ j ∈ (v i).support, monomial j (f ((v i).coeff j))

theorem read_project (f : K →+ E) (v : Word K b) (i : Slot b) (j : ℕ) :
    (project f v i).coeff j = f ((v i).coeff j) := by
  rw [project,finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split
  · rfl
  · next h => rw [notMem_support_iff.mp h, map_zero]

theorem has_entry (v : Word K b) (hv : v ≠ 0) : ∃ i j, (v i).coeff j ≠ 0 := by
  by_contra! h
  apply hv
  funext i
  exact Polynomial.ext (fun j => (h i j).trans (coeff_zero _).symm)

theorem project_fits (f : K →+ E) (q : Word K b) (hf : Fits m q) : Fits m (project f q) := by
  intro i j h
  apply hf i j
  intro he
  exact h (by rw [read_project, he, map_zero])

/-- Coefficientwise projection intertwines a layer when f intertwines its scalar entries. -/
theorem change_layer (S : Gate K b) (T : Gate E b) (f : K →+ E)
    (hs : ∀ i j x, f (S i j * x) = T i j * f x) (v : Word K b) :
    project f (W S *ᵥ v) = W T *ᵥ project f v := by
  have h (i : Slot b) (n : ℕ) :
      f (((constMat S *ᵥ v) i).coeff n) = ((constMat T *ᵥ project f v) i).coeff n := by
    simp only [constant_action, finsetSum_coeff, coeff_C_mul, map_sum, hs, read_project]
  funext i
  apply Polynomial.ext
  intro n
  rw [read_project,layer,layer]
  by_cases hi : early i
  · rw [delay,delay,if_pos hi,if_pos hi]
    cases n with
    | zero => simp
    | succ j => rw [coeff_X_mul,coeff_X_mul,h]
  · rw [delay,delay,if_neg hi,if_neg hi,one_mul,one_mul,h]

theorem change_return (S : Gate K b) (T : Gate E b) (f : K →+ E)
    (hs : ∀ i j x, f (S i j * x) = T i j * f x) (v : Word K b) {n : ℕ}
    (h : (W S ^ n) *ᵥ v = v) : (W T ^ n) *ᵥ project f v = project f v := by
  have hp (j : ℕ) : (W T ^ j) *ᵥ project f v = project f ((W S ^ j) *ᵥ v) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ' (W S), ← mulVec_mulVec, ← mulVec_mulVec, ih, change_layer S T f hs]
  rw [hp,h]

/-- One dual functional can preserve a chosen nonzero coefficient and the whole return.
    There is no claim that it preserves a non-base-field eigenvalue before powering. -/
theorem descend [Algebra K E] (S : Gate K b) {n : ℕ} (q : Word E b)
    (hn : q ≠ 0) (hf : Fits m q)
    (h : (W (S.map (algebraMap K E)) ^ n) *ᵥ q = q) :
    ∃ u : Word K b, u ≠ 0 ∧ Fits m u ∧ (W S ^ n) *ᵥ u = u := by
  obtain ⟨i,j,hij⟩ := has_entry q hn
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hij
  refine ⟨project φ.toAddMonoidHom q, ?_, project_fits _ q hf, ?_⟩
  · intro hz
    have e := read_project φ.toAddMonoidHom q i j
    rw [hz,Pi.zero_apply,coeff_zero] at e
    exact zero_ne_one (e.trans hφ)
  · refine change_return _ _ _ ?_ _ h
    intro i j x
    change φ (algebraMap K E (S i j) * x) = S i j * φ x
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
end Quantum.Frame
