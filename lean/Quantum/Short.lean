import Quantum.Reciprocal
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}

theorem iter_eig (S : Gate K b) (a : K) (q : Word K b)
    (h : W S *ᵥ q = C a • q) (n : ℕ) :
    (W S ^ n) *ᵥ q = C (a ^ n) • q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ, map_mul]

/-- From a singular constant-edge pencil to a short returning word. -/
theorem from_edge (S J : Gate K (2*m)) (hc : Compatible S J)
    (a : K) {n : ℕ} (hn : 0 < n) (hr : a ^ n = 1) (hz : (pencil S a).det = 0) :
    ∃ q : Word K (2*m), q ≠ 0 ∧ Fits m q ∧ (W S ^ n) *ᵥ q = q := by
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hr
    exact zero_ne_one hr
  have finish (u : Word K (2*m)) (hu : u ≠ 0) (hd : ∀ i, (u i).natDegree ≤ m)
      (c : K) (h0 : c ≠ 0) (hp : c ^ n = 1) (he : W S *ᵥ u = C c • u) :
      ∃ q : Word K (2*m), q ≠ 0 ∧ Fits m q ∧ (W S ^ n) *ᵥ q = q := by
    refine ⟨u,hu,position_bound u hd (upper_zero S u c h0 he),?_⟩
    rw [iter_eig S c u he, hp, map_one, one_smul]
  obtain ⟨u,hu,hd,h⟩ :=
    short_side (pencil S a) cost (pencil_cost S a) (budget (2*m)).le hz
  rcases h with h|h
  · rw [pencil, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h
    exact finish u hu hd a ha hr h
  · rw [pencil, vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at h
    obtain ⟨q,hq,hqd,he⟩ := reciprocal S J hc a ha u hu hd h
    exact finish q hq hqd _ (inv_ne_zero ha) (by rw [inv_pow, hr, inv_one]) he
end Quantum.Frame
