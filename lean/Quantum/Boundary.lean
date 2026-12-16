import Quantum.Observe
open Matrix
namespace Quantum

variable {K : Type*} [Field K] {b : ℕ}
abbrev Block (K : Type*) (b : ℕ) := Matrix (Fin b) (Fin b) K
abbrev Site (K : Type*) (b : ℕ) := Fin b → K
abbrev Triple (K : Type*) (b : ℕ) := Site K b × Site K b × Site K b

def step (A C D : Block K b) (q : Triple K b) : Triple K b :=
  (C *ᵥ q.1 + D *ᵥ q.2.1, A *ᵥ q.2.2, C *ᵥ q.2.2)

def out (A B : Block K b) (q : Triple K b) : Site K b :=
  A *ᵥ q.1 + B *ᵥ q.2.1

def quiet (A B C D : Block K b) (q : Triple K b) (n : ℕ) : Prop :=
  ∀ j < n, out A B ((step A C D)^[j] q) = 0

variable (A B C D U : Block K b) (a : K)
def testBlock : Block K b := A * (a • D - U * B) * A + (a • B) * A * C

theorem last_slot (q : Triple K b) (j : ℕ) :
    ((step A C D)^[j] q).2.2 = (C ^ j) *ᵥ q.2.2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← mulVec_mulVec]
    exact congrArg C.mulVec ih

/-- Eliminate the initial label with U A = a C. For a=1 this is the paper's Schur complement.
No converse is used when a vanishes. -/
theorem two_steps (hu : U * A = a • C) (q : Triple K b)
    (h : out A B (step A C D q) = 0) :
    testBlock A B C D U a *ᵥ q.2.2 = a • out A B (step A C D (step A C D q)) := by
  let z := C *ᵥ q.1 + D *ᵥ q.2.1
  change A *ᵥ z + B *ᵥ (A *ᵥ q.2.2) = 0 at h
  have he := congrArg U.mulVec h
  rw [mulVec_add, mulVec_zero, mulVec_mulVec z, hu, smul_mulVec] at he
  have e : - (U *ᵥ (B *ᵥ (A *ᵥ q.2.2))) = a • (C *ᵥ z) := (eq_neg_of_add_eq_zero_left he).symm
  change _ = a • (A *ᵥ (C *ᵥ z + D *ᵥ (A *ᵥ q.2.2)) + B *ᵥ (A *ᵥ (C *ᵥ q.2.2)))
  simp only [testBlock, add_mulVec, ← mulVec_mulVec, sub_mulVec, smul_mulVec]
  rw [sub_eq_add_neg, e, add_comm (a • (D *ᵥ _)), ← smul_add, mulVec_smul, smul_add a (A *ᵥ _) (B *ᵥ _)]

theorem third_onward (hu : U * A = a • C) (q : Triple K b) (j : ℕ)
    (h : out A B ((step A C D)^[j+1] q) = 0) :
    testBlock A B C D U a *ᵥ ((C ^ j) *ᵥ q.2.2) = a • out A B ((step A C D)^[j+2] q) := by
  rw [Function.iterate_succ_apply'] at h
  rw [← last_slot A C D q j, Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact two_steps A B C D U a hu _ h

theorem tests (hu : U * A = a • C) (q : Triple K b) (h : quiet A B C D q (b+2)) :
    ∀ j : ℕ, j < b → testBlock A B C D U a *ᵥ ((C ^ j) *ᵥ q.2.2) = 0 := by
  intro j hj
  rw [third_onward A B C D U a hu q j (h _ (by omega)), h _ (by omega), smul_zero]

theorem quiet_forever (hu : U * A = (1:K) • C) (q : Triple K b)
    (h : quiet A B C D q (b+2)) (j : ℕ) :
    out A B ((step A C D)^[j] q) = 0 := by
  induction j with
  | zero => exact h _ (by omega)
  | succ j ih =>
    cases j with
    | zero => exact h _ (by omega)
    | succ i =>
      have hz := observe C _ _ (tests A B C D U 1 hu q h) i
      rw [third_onward A B C D U 1 hu q i ih, one_smul] at hz
      exact hz
end Quantum
