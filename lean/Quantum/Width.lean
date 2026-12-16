import Quantum.Projection
import Quantum.Speed
import Quantum.Split
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}


theorem extend_gate (S J : Gate K b) (hc : Compatible S J) {E : Type*} [Field E]
    (f : K →+* E) : Compatible (S.map f) (J.map f) := by
  refine ⟨hc.1.map f.mapMatrix, ?_, ?_⟩
  · have h := congrArg f.mapMatrix hc.2.1
    rw [map_mul,map_mul] at h
    exact h
  · intro i j hij
    rw [map_apply, hc.2.2 i j hij, map_zero]

/-- A fixed nonzero polynomial word has a short representative fixed by the
    same iterate, over its own field. n need not be a unit in K. -/
theorem fixed_width (S J : Gate K (2*m)) (hc : Compatible S J)
    {n : ℕ} (hn : 0 < n) (v : Word K (2*m)) (hv : v ≠ 0) (h : (W S ^ n) *ᵥ v = v) :
    ∃ u : Word K (2*m), u ≠ 0 ∧ Fits m u ∧ (W S ^ n) *ᵥ u = u := by
  let E := AlgebraicClosure K
  let f := algebraMap K E
  let w := project f.toAddMonoidHom v
  have hw : w ≠ 0 := by
    intro hz
    obtain ⟨i,j,hi⟩ := has_entry v hv
    have h0 := read_project f.toAddMonoidHom v i j
    change (w i).coeff j = f _ at h0
    rw [hz,Pi.zero_apply,coeff_zero] at h0
    exact hi (f.injective (h0.symm.trans (map_zero f).symm))
  have he : (W (S.map f) ^ n) *ᵥ w = w :=
    change_return S _ f.toAddMonoidHom (fun i j x => map_mul f (S i j) x) _ h
  obtain ⟨q,hq,hf,hr⟩ := closed_field _ _ (extend_gate S J hc f) hn w hw he
  exact descend S q hq hf hr

/-- Oriented polynomial width theorem. This uses only the two stated block
    conditions and is independent of any interpretation as a quantum circuit. -/
theorem oriented_width (S J : Gate K (2*m)) {k t : ℕ} (v : Word K (2*m))
    (hk : 0 < k) (hv : v ≠ 0) (hc : Compatible S J) (hs : Lower S)
    (h : Travels S k t v) :
    t = k ∧ ∃ q : Word K (2*m), q ≠ 0 ∧ Fits m q ∧ (W S ^ (2*k)) *ᵥ q = q := by
  have e := speed S hs hk v hv h
  subst t
  have hz : (W S ^ (2*k)) *ᵥ v = v := (smul_right_inj (pow_ne_zero k X_ne_zero)).mp h
  exact ⟨rfl, fixed_width S J hc (by omega) v hv hz⟩
end Quantum.Frame
