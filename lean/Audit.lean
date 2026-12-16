import Quantum
import Quantum.Predecessor
import Contract
open Quantum Matrix Polynomial

-- These comparisons are independent consumers of the exported theorems.
section
variable {K : Type*} [Field K] {N d B r b : ℕ}
example (H : Matrix (Fin N) (Fin N) K[X]) : MaximalMinor H d B := maximal_minor H
example (C : Matrix (Fin b) (Fin b) K) (L : Matrix (Fin r) (Fin b) K) :
    Observability C L ∧ Invariance C L ∧ Restriction C L :=
  ⟨observe C L, invariant C L, restriction_bijective C L⟩
example (H : Matrix (Fin N) (Fin N) K[X]) (hlt : d < N)
    (hr : (H.map (algebraMap K[X] (FractionRing K[X]))).rank = d)
    (hb : ∀ i j : Fin d ↪ Fin N, (H.submatrix i j).det.natDegree ≤ B) :
    ∃ (u v : Fin N → K[X]) (r s : ℕ), u ≠ 0 ∧ v ≠ 0 ∧ H *ᵥ u = 0 ∧ v ᵥ* H = 0 ∧
      (∀ i, (u i).natDegree ≤ r) ∧ (∀ i, (v i).natDegree ≤ s) ∧ r+s ≤ B :=
  maximal_minor H hlt hr hb
example (C : Matrix (Fin 0) (Fin 0) K) (L : Matrix (Fin r) (Fin 0) K)
    (w : Fin 0 → K) (j : ℕ) : L *ᵥ ((C ^ j) *ᵥ w) = 0 :=
  observe C L w (fun i hi => (Nat.not_lt_zero i hi).elim) j
end
#print axioms Quantum.leftRows
#print axioms Quantum.rightCols
#print axioms Quantum.borderDegree
#print axioms Quantum.borderNonzero
#print axioms Quantum.determined
#print axioms Quantum.last_slot
#print axioms Quantum.two_steps
#print axioms Quantum.third_onward
#print axioms Quantum.tests
#print axioms Quantum.quiet_forever
#print axioms Quantum.row_bound
#print axioms Quantum.short_side
#print axioms Quantum.unique_weight
#print axioms Quantum.interior_nonzero
#print axioms Quantum.transfer_blocks
#print axioms Quantum.transfer_phase
#print axioms Quantum.SixF_valid
#print axioms Quantum.SixF_excludes
#print axioms Quantum.SixR_valid
#print axioms Quantum.SixR_excludes
#print axioms Quantum.FiveF_valid
#print axioms Quantum.FiveF_excludes
#print axioms Quantum.FiveR_valid
#print axioms Quantum.FiveR_excludes
#print axioms Quantum.IntegerF_valid
#print axioms Quantum.IntegerF_excludes
#print axioms Quantum.IntegerR_valid
#print axioms Quantum.IntegerR_excludes
#print axioms Quantum.factors
#print axioms Quantum.degreePair
#print axioms Quantum.maximal_minor
#print axioms Quantum.observe
#print axioms Quantum.mem_stable
#print axioms Quantum.invariant
#print axioms Quantum.restriction_bijective
#print axioms Quantum.shift_control
#print axioms Quantum.pivot
#print axioms Quantum.vanish
#print axioms Quantum.observed_zero
#print axioms Quantum.unscale
#print axioms Quantum.no_six
#print axioms Quantum.mem_permanent
#print axioms Quantum.step_closed
#print axioms Quantum.step_bijective
#print axioms Quantum.predecessor

section
open Quantum.Frame
variable {K : Type*} [Field K] {m k t : ℕ} {j : ℤ}
variable (S R J : Gate K (2*m)) (q : Chain K (2*m)) (v : Word K (2*m))
example : OrientedBound S J k t v := oriented_width S J v
example : ChainBound S J k j q := chain_width S J q
example : PhysicalBound R J k j q := physical_width R J q

-- A separate consumer with the endpoints and signed shift expanded.
example (form : CellForm J) (sym : Rᵀ * J * R = J) (hp : Perfect R) (hk : 0 < k)
    (hn : q ≠ 0) (hb : ∃ a z : ℤ, ∀ i, q i ≠ 0 → a ≤ i ∧ i ≤ z)
    (h : ∀ z : ℤ, evolve R q (2*k) z = q (z-2*j)) :
    |j| = (k : ℤ) ∧ ∃ r : ℤ → Fin (2*m) → K, r ≠ 0 ∧
      (∃ a : ℤ, ∀ i, r i ≠ 0 → a ≤ i ∧ i < a + ((2*m+1 : ℕ) : ℤ)) ∧
      (∀ z : ℤ, evolve R r (2*k) z = r (z-2*j)) :=
  physical_width R J q form sym hp hk hn hb h
end

-- New theorem inventory
#print axioms Quantum.Frame.Packs.action
#print axioms Quantum.Frame.Packs.one_layer
#print axioms Quantum.Frame.Packs.motion
#print axioms Quantum.Frame.Packs.pad
#print axioms Quantum.Frame.Packs.pad_many
#print axioms Quantum.Frame.Packs.translate
#print axioms Quantum.Frame.Packs.to_return
#print axioms Quantum.Frame.left_chain
#print axioms Quantum.Frame.Packs.even
#print axioms Quantum.Frame.Packs.odd
#print axioms Quantum.Frame.Packs.same_word
#print axioms Quantum.Frame.Packs.same_chain
#print axioms Quantum.Frame.zero_packs
#print axioms Quantum.Frame.Packs.nonzero
#print axioms Quantum.Frame.bond_zero
#print axioms Quantum.Frame.pack_bounded
#print axioms Quantum.Frame.unpack_packs
#print axioms Quantum.Frame.short_unpack
#print axioms Quantum.Frame.phase_match
#print axioms Quantum.Frame.v_coordinates
#print axioms Quantum.Frame.v_term
#print axioms Quantum.Frame.v_weyl
#print axioms Quantum.Frame.row_form
#print axioms Quantum.Frame.single_input
#print axioms Quantum.Frame.lower_left
#print axioms Quantum.Frame.lower_right
#print axioms Quantum.Frame.physical_layer
#print axioms Quantum.Frame.evolution
#print axioms Quantum.Frame.returns_iff
#print axioms Quantum.Frame.physical_width
#print axioms Quantum.Frame.read_project
#print axioms Quantum.Frame.has_entry
#print axioms Quantum.Frame.project_fits
#print axioms Quantum.Frame.change_layer
#print axioms Quantum.Frame.change_return
#print axioms Quantum.Frame.descend
#print axioms Quantum.Frame.v_form
#print axioms Quantum.Frame.v_perfect
#print axioms Quantum.Frame.v_actions
#print axioms Quantum.Frame.v_bond
#print axioms Quantum.Frame.v_run
#print axioms Quantum.Frame.v_return
#print axioms Quantum.Frame.v_nonzero
#print axioms Quantum.Frame.v_bounded
#print axioms Quantum.Frame.v_instance
#print axioms Quantum.Frame.flip_const
#print axioms Quantum.Frame.flip_next
#print axioms Quantum.Frame.flip_X
#print axioms Quantum.Frame.commute_delay
#print axioms Quantum.Frame.reciprocal
#print axioms Quantum.Frame.iter_eig
#print axioms Quantum.Frame.from_edge
#print axioms Quantum.Frame.layer
#print axioms Quantum.Frame.constant_action
#print axioms Quantum.Frame.const_bound
#print axioms Quantum.Frame.budget
#print axioms Quantum.Frame.pencil_cost
#print axioms Quantum.Frame.position_bound
#print axioms Quantum.Frame.upper_zero
#print axioms Quantum.Frame.exchange_twice
#print axioms Quantum.Frame.twice
#print axioms Quantum.Frame.ref_compatible
#print axioms Quantum.Frame.mirror_bond
#print axioms Quantum.Frame.mirror_gate
#print axioms Quantum.Frame.mirror_layer
#print axioms Quantum.Frame.mirror_return
#print axioms Quantum.Frame.mirror_ne
#print axioms Quantum.Frame.mirror_bounded
#print axioms Quantum.Frame.mirror_within
#print axioms Quantum.Frame.chain_width
#print axioms Quantum.Frame.advance
#print axioms Quantum.Frame.divide
#print axioms Quantum.Frame.shift_bottom
#print axioms Quantum.Frame.all_shifts
#print axioms Quantum.Frame.speed
#print axioms Quantum.Frame.eigenvalue
#print axioms Quantum.Frame.closed_field
#print axioms Quantum.Frame.extend_gate
#print axioms Quantum.Frame.fixed_width
#print axioms Quantum.Frame.oriented_width
