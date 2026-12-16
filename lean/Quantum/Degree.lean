import Quantum.Minors

open Matrix Polynomial Module
namespace Quantum
variable {K : Type*} [Field K] {N d B m : ℕ}

theorem row_bound (H : Matrix (Fin N) (Fin N) K[X]) (w : Fin N → ℕ)
    (h : ∀ i j, (H i j).natDegree ≤ w i) (hw : ∑ i, w i ≤ B) :
    minorBound H d B := by
  intro r c
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast, zero_add]
  apply (natDegree_prod_le _ _).trans
  let e := σ.toEmbedding.trans r
  calc
    _ ≤ ∑ i, w (e i) := Finset.sum_le_sum fun i _ => h _ _
    _ = ∑ i ∈ Finset.univ.map e, w i := (Finset.sum_map _ e w).symm
    _ ≤ ∑ i, w i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ _ := hw

private theorem rank_drop {F : Type*} [Field F] (M : Matrix (Fin N) (Fin N) F)
    (h : M.det = 0) : M.rank < N := by
  apply lt_of_le_of_ne M.rank_le_width
  intro he
  have hi : LinearIndependent F M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← M.rank_eq_finrank_span_row, Fintype.card_fin, he]
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hi)).ne_zero h

/-- From singularity and row budgets alone, produce a short vector on one side.
For the moving pencil w is 1 on the first 2m rows and 0 elsewhere. -/
theorem short_side (H : Matrix (Fin N) (Fin N) K[X]) (w : Fin N → ℕ)
    (h : ∀ i j, (H i j).natDegree ≤ w i) (hw : ∑ i, w i ≤ 2*m) (hz : H.det = 0) :
    ∃ u : Fin N → K[X], u ≠ 0 ∧ (∀ i, (u i).natDegree ≤ m) ∧
      (H *ᵥ u = 0 ∨ u ᵥ* H = 0) := by
  let f := algebraMap K[X] (FractionRing K[X])
  have hm : (H.map f).det = 0 := by
    change (f.mapMatrix H).det = 0
    rw [← f.map_det, hz, map_zero]
  obtain ⟨u, v, a, b, hu, hv, hr, hl, ha, hb, hs⟩ :=
    maximal_minor H (rank_drop _ hm) rfl (row_bound H w h hw)
  by_cases har : a ≤ m
  · exact ⟨u, hu, fun i => (ha i).trans har, .inl hr⟩
  · have hbl : b ≤ m := by omega
    exact ⟨v, hv, fun i => (hb i).trans hbl, .inr hl⟩
end Quantum
