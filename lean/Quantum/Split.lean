import Quantum.Short
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}

private theorem eval_linear (S : Gate K b) (a : K) :
    aeval (W S) (X - C a) = pencil S a := by
  rw [map_sub, aeval_X, aeval_C, pencil]
  congr 1
  rw [Algebra.algebraMap_eq_smul_one]
  apply Matrix.ext
  intro i j
  simp [Matrix.one_apply, Algebra.smul_def]

private theorem factor (S : Gate K b) (s : Multiset K)
    (h : (aeval (W S) (s.map fun x => X - C x).prod).det = 0) :
    ∃ a ∈ s, (pencil S a).det = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, eval_linear, det_mul] at h
    rcases mul_eq_zero.mp h with h0|h1
    · exact ⟨a, Multiset.mem_cons_self _ _, h0⟩
    · obtain ⟨x,hx,e⟩ := ih h1
      exact ⟨x, Multiset.mem_cons_of_mem hx, e⟩

/-- The multiset keeps repeated roots, including when the characteristic divides n. -/
theorem eigenvalue [IsAlgClosed K] (S : Gate K b) {n : ℕ} (hn : 0 < n)
    (v : Word K b) (hv : v ≠ 0) (h : (W S ^ n) *ᵥ v = v) :
    ∃ a : K, a ^ n = 1 ∧ (pencil S a).det = 0 := by
  let p : K[X] := X ^ n - C 1
  have he : (aeval (W S) p).det = 0 := by
    by_contra hdet
    apply hv
    apply mulVec_injective_of_det_ne_zero hdet
    simp [p,sub_mulVec,h]
  have hm : p.Monic := monic_X_pow_sub_C 1 hn.ne'
  have hf := (IsAlgClosed.splits p).eq_prod_roots_of_monic hm
  have hz := factor S p.roots (by rw [← hf]; exact he)
  obtain ⟨a,ha,hz⟩ := hz
  refine ⟨a,?_,hz⟩
  have e := (mem_roots hm.ne_zero).mp ha
  simpa [IsRoot, p, sub_eq_zero] using e

theorem closed_field [IsAlgClosed K] (S J : Gate K (2*m)) (hc : Compatible S J)
    {n : ℕ} (hn : 0 < n) (v : Word K (2*m)) (hv : v ≠ 0) (h : (W S ^ n) *ᵥ v = v) :
    ∃ q : Word K (2*m), q ≠ 0 ∧ Fits m q ∧ (W S ^ n) *ᵥ q = q := by
  obtain ⟨a,ha,hz⟩ := eigenvalue S hn v hv h
  exact from_edge S J hc a hn ha hz
end Quantum.Frame
