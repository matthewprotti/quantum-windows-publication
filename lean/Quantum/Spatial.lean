import Quantum.Motion
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}

theorem exchange_twice (i : Slot b) : exchange b (exchange b i) = i := by
  cases i using Fin.addCases <;> simp only [exchange, Fin.append_left, Fin.append_right]

def swapEquiv (b : ℕ) : Slot b ≃ Slot b :=
  ⟨exchange b,exchange b,exchange_twice,exchange_twice⟩

omit [Field K] in
theorem twice (S : Gate K b) : reflected (reflected S) = S := by
  apply Matrix.ext
  intro i j
  simp only [reflected, submatrix_apply, exchange_twice]

theorem ref_compatible (S J : Gate K b) (hc : Compatible S J) :
    Compatible (reflected S) (reflected J) := by
  let τ := swapEquiv b
  have mult (M N : Gate K b) : reflected M * reflected N = reflected (M*N) :=
    submatrix_mul_equiv M N τ τ τ
  refine ⟨hc.1.map (reindexAlgEquiv K K τ),?_,?_⟩
  · change reflected S * reflected J * reflected Sᵀ = _
    rw [mult, mult, hc.2.1]
  · intro i j hij
    apply hc.2.2
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [exchange, Fin.append_left, Fin.append_right] <;>
      simp [side,early] at hij ⊢

omit [Field K] in
theorem mirror_bond (q : Chain K b) (z : ℤ) (i : Slot b) :
    bond (mirror q) z (exchange b i) = bond q (-z) i := by
  cases i using Fin.addCases <;>
    simp only [bond,exchange,Fin.append_left,Fin.append_right,mirror] <;> congr 1 <;> omega

theorem mirror_gate (S : Gate K b) (q : Chain K b) (z : ℤ) (i : Slot b) :
    (reflected S *ᵥ bond (mirror q) z) i = (S *ᵥ bond q (-z)) (exchange b i) := by
  simp only [mulVec,dotProduct]
  rw [← Equiv.sum_comp (swapEquiv b) (fun j => reflected S i j * bond (mirror q) z j)]
  apply Finset.sum_congr rfl
  intro j _
  change S (exchange b i) (exchange b (exchange b j)) * bond (mirror q) z (exchange b j) = _
  rw [exchange_twice,mirror_bond]

theorem mirror_layer (S : Gate K b) (q : Chain K b) (n : ℕ) :
    applyLayer (reflected S) n (mirror q) = mirror (applyLayer S n q) := by
  funext z i
  change applyLayer _ _ _ _ _ = applyLayer _ _ _ (1-z) i
  rw [applyLayer, applyLayer]
  by_cases h : (z + n)%2 = 0
  · rw [if_pos h,if_neg (by omega),mirror_gate,show 1-z-1 = -z by omega]
    simp only [exchange, Fin.append_right]
  · rw [if_neg h,if_pos (by omega),mirror_gate,show -(z-1) = 1-z by omega]
    simp only [exchange, Fin.append_left]

theorem mirror_return (S : Gate K b) (q : Chain K b) {k : ℕ} {j : ℤ}
    (h : Returns S k j q) : Returns (reflected S) k (-j) (mirror q) := by
  have he (n : ℕ) : circuit (reflected S) (mirror q) n = mirror (circuit S q n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [circuit,circuit,ih,mirror_layer]
  intro z
  rw [he,mirror,mirror,h]
  congr 1
  omega

theorem mirror_ne {q : Chain K b} (h : q ≠ 0) : mirror q ≠ 0 := by
  intro he
  apply h
  funext z
  have hh := congrFun he (1-z)
  simpa [mirror] using hh

theorem mirror_bounded {q : Chain K b} (h : Bounded q) : Bounded (mirror q) := by
  obtain ⟨a,c,h⟩ := h
  refine ⟨1-c,1-a,fun z hz => ?_⟩
  have := h (1-z) hz
  omega

theorem mirror_within {q : Chain K b} {w : ℕ} (h : Within w q) : Within w (mirror q) := by
  obtain ⟨a,h⟩ := h
  refine ⟨2-a-w,fun z hz => ?_⟩
  have := h (1-z) hz
  omega

/-- Width theorem for the actual two-layer homogeneous label circuit on ℤ.
    The output preserves the signed displacement and the tested number of periods. -/
theorem chain_width (S J : Gate K (2*m)) {k : ℕ} {j : ℤ} (q : Chain K (2*m))
    (hk : 0 < k) (hq : q ≠ 0) (hb : Bounded q) (hc : Compatible S J)
    (hl : Lower S) (hr : Lower (reflected S)) (h : Returns S k j q) :
    |j| = (k : ℤ) ∧ ∃ r : Chain K (2*m), r ≠ 0 ∧ Within (2*m+1) r ∧ Returns S k j r := by
  by_cases hj : j ≤ 0
  · have e : j = -(((-j).toNat : ℕ) : ℤ) := by omega
    rw [e] at h ⊢
    obtain ⟨ht,g⟩ := left_chain S J q hk hq hb hc hl h
    exact ⟨by rw [ht, abs_neg, abs_of_nonneg (by omega)],g⟩
  · have he := mirror_return S q h
    have e : (j.toNat : ℤ) = j := by omega
    rw [← e] at he
    obtain ⟨ht,r,h0,hw,hg⟩ :=
      left_chain _ _ _ hk (mirror_ne hq) (mirror_bounded hb) (ref_compatible S J hc) hr he
    have hret := mirror_return _ _ hg
    rw [twice, neg_neg, e] at hret
    exact ⟨by rw [abs_of_pos (by omega)]; omega,mirror r,mirror_ne h0,mirror_within hw,hret⟩
end Quantum.Frame
