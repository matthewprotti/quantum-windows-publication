import Quantum.Defs

open Matrix Polynomial Module Submodule
namespace Quantum
variable {F K : Type*} [Field F] [Field K] {N m n d : ℕ}

private theorem basisRows (M : Matrix (Fin m) (Fin n) F) (hr : M.rank = d) :
    ∃ i : Fin d ↪ Fin m, LinearIndependent F (M.submatrix i id).row := by
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' F M.row
  let : Fintype κ := Fintype.ofInjective a ha
  have hc : Fintype.card κ = d := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs,
      ← M.rank_eq_finrank_span_row, hr]
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨⟨a ∘ e, ha.comp e.injective⟩, hi.comp e e.injective⟩

private theorem fieldPivot (M : Matrix (Fin N) (Fin N) F) (hr : M.rank = d) :
    ∃ i j : Fin d ↪ Fin N, (M.submatrix i j).det ≠ 0 := by
  obtain ⟨i, hi⟩ := basisRows M hr
  have hr' : (M.submatrix i id)ᵀ.rank = d := by
    rw [rank_transpose, LinearIndependent.rank_matrix hi, Fintype.card_fin]
  obtain ⟨j,hj⟩ := basisRows _ hr'
  have hc : LinearIndependent F (M.submatrix i j).col := hj
  exact ⟨i,j, ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hc)).ne_zero⟩

private theorem extendIndex (i : Fin d ↪ Fin N) (hlt : d < N) :
    ∃ r : Fin (d+1) ↪ Fin N, r ∘ Fin.succ = i := by
  have hs : ¬Function.Surjective i := by
    intro h
    have := Fintype.card_le_of_surjective i h
    simp only [Fintype.card_fin] at this
    exact Nat.not_le.mpr hlt this
  unfold Function.Surjective at hs
  obtain ⟨x,hx⟩ := not_forall.mp hs
  refine ⟨⟨Fin.cons x i, Fin.cons_injective_iff.mpr ⟨hx, i.injective⟩⟩, ?_⟩
  funext t
  change (Fin.cons x (⇑i) : Fin (d+1) → Fin N) t.succ = _
  simp

/-- Extend a full rank minor by any unused row and column. This includes d=0. -/
theorem pivot (H : Matrix (Fin N) (Fin N) K[X]) (hlt : d < N)
    (hr : (H.map (algebraMap K[X] (FractionRing K[X]))).rank = d) :
    ∃ r c : Fin (d+1) ↪ Fin N, (H.submatrix (r ∘ Fin.succ) (c ∘ Fin.succ)).det ≠ 0 := by
  obtain ⟨i,j,hij⟩ := fieldPivot _ hr
  obtain ⟨r,hr'⟩ := extendIndex i hlt
  obtain ⟨c,hc'⟩ := extendIndex j hlt
  refine ⟨r,c,?_⟩
  rw [hr',hc']
  intro hz
  apply hij
  let f := algebraMap K[X] (FractionRing K[X])
  change (f.mapMatrix (H.submatrix i j)).det = 0
  rw [← f.map_det, hz, map_zero]

def nextVanish (H : Matrix (Fin N) (Fin N) K[X]) (d : ℕ) : Prop :=
  ∀ i j : Fin (d+1) → Fin N, (H.submatrix i j).det = 0

theorem vanish (H : Matrix (Fin N) (Fin N) K[X])
    (hr : (H.map (algebraMap K[X] (FractionRing K[X]))).rank = d) : nextVanish H d := by
  intro i j
  let f := algebraMap K[X] (FractionRing K[X])
  apply IsFractionRing.injective K[X] (FractionRing K[X])
  rw [map_zero, RingHom.map_det]
  change ((H.map f).submatrix i j).det = 0
  by_contra h
  have hl := rank_submatrix_le (H.map f) i j
  rw [rank_of_det_ne_zero h, Fintype.card_fin, show (H.map f).rank = d from hr] at hl
  exact Nat.not_succ_le_self _ hl

end Quantum
