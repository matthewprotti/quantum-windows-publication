import Quantum.Defs
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
open Polynomial
namespace Quantum
variable {K : Type*} [Field K]

/-- Weight separation under the integer substitution z=t^N, x=λt^n. -/
theorem unique_weight {b h i n N : ℕ} (hs : b ≤ h+i) (hn : 0 < n)
    (hi : n < N) (hne : (h,i) ≠ (0,b)) : n*b < N*h+n*i := by
  by_cases e : h = 0
  · subst h
    have hib : i ≠ b := fun e => hne (by rw [e])
    simpa using Nat.mul_lt_mul_of_pos_left (show b < i by omega) hn
  calc
    _ ≤ n*(h+i) := Nat.mul_le_mul_left n hs
    _ = n*h+n*i := Nat.mul_add _ _ _
    _ < _ := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hi (Nat.pos_of_ne_zero e)) _

/-- No cancellation of the distinguished term over *any* field, with no
assumption that N is a unit in that field. The input is the monomial support. -/
theorem interior_nonzero (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → K)
    (z : K) (hz : z ≠ 0) {b n N : ℕ} (hn : 0 < n) (hi : n < N)
    (h0 : (0,b) ∈ S) (ha : a (0,b) ≠ 0)
    (hs : ∀ t ∈ S, b ≤ t.1 + t.2) :
    (∑ t ∈ S, monomial (N*t.1+n*t.2) (a t * z^t.2) : K[X]) ≠ 0 := by
  intro h
  have eq := congrArg (fun P : K[X] => P.coeff (n*b)) h
  simp only [finsetSum_coeff, coeff_zero] at eq
  rw [Finset.sum_eq_single_of_mem (0,b) h0] at eq
  · simp [ha, hz] at eq
  · intro t ht he
    have e := (unique_weight (hs t ht) hn hi he).ne
    simp [coeff_monomial, Ne.symm e]

/-- The two Kronecker constraints in the qutrit transfer entry. -/
theorem transfer_blocks (a b c d u v A B : ZMod 3) :
    ((u+A)-u = (c+a)-c ∧ (v-B)-v = d-(d-b)) ↔ A=a ∧ B = -b := by
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, neg_eq_iff_eq_neg]

/-- The phase on the allowed block equals output phase minus input phase.
This identity only concerns the exponents in F3. -/
theorem transfer_phase (a b c d u v : ZMod 3) :
    (2*(c+a)-(u+a))*(v-d) + (2*c-u)*(2*d-v-(d-b)) = a*v-b*u-(a*d+b*c) := by
  have h : (3 : ZMod 3) = 0 := by decide +kernel
  calc
    _ = a*v-b*u-(a*d+b*c) + 3*b*c := by ring
    _ = _ := by rw [h,zero_mul,zero_mul,add_zero]
end Quantum
