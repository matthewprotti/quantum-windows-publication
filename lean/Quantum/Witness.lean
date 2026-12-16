import Quantum.Boundary
open Matrix
namespace Quantum
abbrev Sq := Block ℤ 4

/-- All identities here are over the integers. J0,...,J3 express a scaled left
inverse of the four stacked tests. Z is an analogous certificate for A. -/
structure Witness where
  A : Sq
  B : Sq
  C : Sq
  D : Sq
  U : Sq
  G : Sq
  J0 : Sq
  J1 : Sq
  J2 : Sq
  J3 : Sq
  Z : Sq
  P : Sq
  Q : Sq
  R : Sq
  S : Sq
  a : ℤ
  d : ℤ

def Witness.Valid (w : Witness) : Prop :=
  w.U * w.A = w.a • w.C ∧
  w.G = w.A * (w.a • w.D - w.U * w.B) * w.A + (w.a • w.B) * w.A * w.C ∧
  w.Z * w.A = w.d • (1 : Sq) ∧
  w.P * w.A + w.Q * w.C = w.d • (1 : Sq) ∧
  w.P * w.B + w.Q * w.D = 0 ∧
  w.R * w.A + w.S * w.C = 0 ∧
  w.R * w.B + w.S * w.D = w.d • (1 : Sq) ∧
  w.J0 * w.G + (w.J1 * w.G + (w.J2 * w.G + (w.J3 * w.G) * w.C) * w.C) * w.C =
    w.d • (1 : Sq)

variable {K : Type*} [Field K]
def lift4 (K : Type*) [Field K] : Sq →+* Block K 4 := (Int.castRingHom K).mapMatrix

theorem observed_zero (G C J0 J1 J2 J3 : Block K 4) (d : K) (hd : d ≠ 0)
    (hm : J0 * G + (J1 * G + (J2 * G + (J3 * G) * C) * C) * C = d • (1 : Block K 4))
    (x : Site K 4) (h : ∀ j : ℕ, j < 4 → G *ᵥ ((C ^ j) *ᵥ x) = 0) : x = 0 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [pow_succ, pow_zero, one_mul, one_mulVec, ← mulVec_mulVec] at h0 h1 h2 h3
  have hh := congrArg (fun M : Block K 4 => M *ᵥ x) hm.symm
  simp only [smul_mulVec, one_mulVec, add_mulVec, ← mulVec_mulVec, h0, h1, h2, h3,
     mulVec_zero, add_zero] at hh
  exact (smul_eq_zero.mp hh).resolve_left hd

def excludes (K : Type*) [Field K] (w : Witness) : Prop :=
  ∀ s : K, s ≠ 0 → ∀ q : Triple K 4,
    quiet (s • lift4 K w.A) (s • lift4 K w.B) (s • lift4 K w.C) (s • lift4 K w.D) q 6 → q = 0

theorem unscale (A B C D : Block K 4) (s : K) (hs : s ≠ 0) (q : Triple K 4)
    (h : quiet (s • A) (s • B) (s • C) (s • D) q 6) : quiet A B C D q 6 := by
  have hi (j : ℕ) : (step (s • A) (s • C) (s • D))^[j] q = s^j • (step A C D)^[j] q := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', pow_succ, mul_smul]
      simp only [step, Prod.smul_fst, Prod.smul_snd, smul_mulVec, mulVec_smul,
        smul_add, Prod.smul_mk]
  intro j hj
  have hh := h j hj
  rw [hi] at hh
  simp only [out, Prod.smul_fst, Prod.smul_snd, smul_mulVec, mulVec_smul] at hh
  rw [← smul_add, ← smul_add] at hh
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hs))).resolve_left hs

private theorem eliminate (P Q A B C D : Block K 4) (x y : Site K 4)
    (u : A *ᵥ x + B *ᵥ y = 0) (v : C *ᵥ x + D *ᵥ y = 0) :
    (P*A+Q*C) *ᵥ x + (P*B+Q*D) *ᵥ y = 0 := by
  simp only [add_mulVec, ← mulVec_mulVec]
  rw [add_add_add_comm, ← mulVec_add, ← mulVec_add, u, v, mulVec_zero, mulVec_zero, add_zero]

theorem no_six (w : Witness) (h : w.Valid) (hd : (w.d : K) ≠ 0) : excludes K w := by
  obtain ⟨hU, hG, hZ, h00, h01, h10, h11, hJ⟩ := h
  let f := lift4 K
  have hu := congrArg f hU
  have hg := congrArg f hG
  have hz := congrArg f hZ
  have p00 := congrArg f h00
  have p01 := congrArg f h01
  have p10 := congrArg f h10
  have p11 := congrArg f h11
  have hj := congrArg f hJ
  simp only [map_mul, map_sub, map_add, map_zsmul, map_one, map_zero,
    ← Int.cast_smul_eq_zsmul K] at hu hg hz hj p00 p01 p10 p11
  intro s hs q hqs
  have hq := unscale (f w.A) (f w.B) (f w.C) (f w.D) s hs q hqs
  have ht := tests (f w.A) (f w.B) (f w.C) (f w.D) (f w.U) (w.a : K) hu q hq
  unfold testBlock at ht
  rw [← hg] at ht
  have hw := observed_zero _ _ _ _ _ _ _ hd hj q.2.2 ht
  have h0 := hq 0 (by decide)
  have h1 := hq 1 (by decide)
  simp only [Function.iterate_zero_apply, Function.iterate_one, step, out, hw,
    mulVec_zero, add_zero] at h0 h1
  have h' := congrArg (f w.Z).mulVec h1
  rw [mulVec_mulVec, hz, smul_mulVec, one_mulVec, mulVec_zero] at h'
  have h2 := (smul_eq_zero.mp h').resolve_left hd
  have hx := eliminate (f w.P) (f w.Q) _ _ _ _ _ _ h0 h2
  have hy := eliminate (f w.R) (f w.S) _ _ _ _ _ _ h0 h2
  rw [p00, p01, zero_mulVec, add_zero, smul_mulVec, one_mulVec] at hx
  rw [p10, p11, zero_mulVec, zero_add, smul_mulVec, one_mulVec] at hy
  exact Prod.ext ((smul_eq_zero.mp hx).resolve_left hd)
    (Prod.ext ((smul_eq_zero.mp hy).resolve_left hd) hw)
end Quantum
