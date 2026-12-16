import Quantum.Slot
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}

variable {k t : ℕ} (S : Gate K b)
def bottom (v : Word K b) : Slot b → K := fun i => (v i).coeff 0

theorem advance (v : Word K b) (h : Travels S k t v) : Travels S k t (W S *ᵥ v) := by
  unfold Travels at *
  have hh := congrArg (W S).mulVec h
  rw [mulVec_smul, mulVec_smul, mulVec_mulVec, ← pow_succ'] at hh
  rw [mulVec_mulVec, ← pow_succ]
  exact hh

theorem divide (v : Word K b) (h : Travels S k t v) (hz : bottom v = 0) :
    ∃ y : Word K b, v = X (R := K) • y ∧ Travels S k t y := by
  have hx (i) : X ∣ v i := X_dvd_iff.mpr (congrFun hz i)
  choose y hy using hx
  have e : v = (X : K[X]) • y := funext hy
  refine ⟨y,e,?_⟩
  rw [e] at h
  unfold Travels at h ⊢
  rw [mulVec_smul, smul_comm _ (X : K[X]), smul_comm ((X : K[X])^k) (X : K[X])] at h
  exact (smul_right_inj X_ne_zero).mp h

private theorem peel (u : Word K b) (hS : Lower S)
    (hz : bottom (W S *ᵥ (W S *ᵥ u)) = 0) : bottom (W S *ᵥ u) = 0 := by
  apply hS
  · intro i hi
    simp [bottom, layer, delay, hi]
  · intro i hi
    have h := congrFun hz i
    simp only [bottom, layer, delay, if_neg hi, one_mul, constant_action, finsetSum_coeff,
      coeff_C_mul, Pi.zero_apply] at h
    change (∑ a, S i a * ((W S *ᵥ u) a).coeff 0) = 0
    simpa only [layer, delay, constant_action] using h

private theorem first_zero (v : Word K b) (hS : Lower S) (n : ℕ)
    (hz : bottom ((W S ^ (n+1)) *ᵥ v) = 0) : bottom (W S *ᵥ v) = 0 := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    apply ih
    rw [pow_succ', ← mulVec_mulVec]
    apply peel S _ hS
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← pow_succ', ← pow_succ']
    exact hz

theorem shift_bottom {r s : ℕ} (hrs : r < s) (v w : Word K b)
    (h : (X : K[X]) ^ r • v = (X : K[X]) ^ s • w) : bottom v = 0 := by
  funext i
  have he := congrArg (fun q : Word K b => (q i).coeff r) h
  simpa [bottom, coeff_X_pow_mul', Nat.not_le.mpr hrs] using he

/-- If one cell of shift is lost on the left, the return subspace admits an
    exact division by X at every layer, not just once per period. -/
theorem all_shifts (hS : Lower S) (ht : t < k) (n : ℕ) (v : Word K b) (h : Travels S k t v) :
    ∃ y : Word K b, (W S ^ n) *ᵥ v = (X : K[X]) ^ n • y := by
  induction n generalizing v with
  | zero => exact ⟨v, by simp⟩
  | succ n ih =>
    have hz := shift_bottom ht _ _ h
    have he : 2*k = 2*k-1+1 := by omega
    rw [he] at hz
    obtain ⟨u,hu,ht'⟩ := divide S _ (advance S v h) (first_zero S v hS _ hz)
    obtain ⟨y,hy⟩ := ih u ht'
    refine ⟨y,?_⟩
    rw [pow_succ, ← mulVec_mulVec, hu, mulVec_smul, hy, smul_smul, ← pow_succ']

/-- Elementary speed proof by polynomial divisibility. It does not use a
    splitting field, the characteristic polynomial or a degree expansion. -/
theorem speed (hS : Lower S) (hk : 0 < k) (v : Word K b) (hv : v ≠ 0)
    (h : Travels S k t v) : t = k := by
  by_contra hne
  have van (x : Word K b) (hx : Travels S k t x) : bottom x = 0 := by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · obtain ⟨y,hy⟩ := all_shifts S hS hlt (2*k) x hx
      unfold Travels at hx
      rw [hy, smul_smul, ← pow_add] at hx
      exact shift_bottom (show k < t+2*k by omega) x y hx.symm
    · exact shift_bottom hgt x _ (Eq.symm hx)
  have hv' (j : ℕ) (x : Word K b) (hx : Travels S k t x) (i) : (x i).coeff j = 0 := by
    induction j generalizing x with
    | zero => exact congrFun (van x hx) i
    | succ j ih =>
      obtain ⟨y,hy,hh⟩ := divide S x hx (van x hx)
      rw [hy, Pi.smul_apply, smul_eq_mul, coeff_X_mul]
      exact ih y hh
  apply hv
  funext i
  exact Polynomial.ext fun j => (hv' j v h i).trans (coeff_zero _).symm

end Quantum.Frame
