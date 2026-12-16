import Quantum.Border
open Matrix Polynomial Submodule
namespace Quantum
variable {K : Type*} [Field K] {N d B : ℕ}

/-- The projection of the restricted kernel is a principal ideal.
Lifting a generator avoids clearing unrelated polynomial denominators. -/
theorem factors (H : Matrix (Fin N) (Fin N) K[X]) (r c : Fin (d+1) ↪ Fin N)
    (hp : (H.submatrix (r ∘ Fin.succ) (c ∘ Fin.succ)).det ≠ 0)
    (hz : nextVanish H d) :
    ∃ u v : Fin (d+1) → K[X], u 0 ≠ 0 ∧ v 0 ≠ 0 ∧
      H.submatrix id c *ᵥ u = 0 ∧ v ᵥ* H.submatrix r id = 0 ∧
      ∀ i j, (H.submatrix r c).adjugate i j = u i * v j := by
  let M := H.submatrix id c
  let T := (H.submatrix r c).adjugate
  let π : (Fin (d+1) → K[X]) →ₗ[K[X]] K[X] := LinearMap.proj 0
  let I : Ideal K[X] := (LinearMap.ker M.mulVecLin).map π
  obtain ⟨u, hu, he⟩ := Submodule.mem_map.mp (IsPrincipal.generator_mem I)
  change M *ᵥ u = 0 at hu
  change u 0 = IsPrincipal.generator I at he
  have hdiv (j : Fin (d+1)) : u 0 ∣ T 0 j := by
    rw [he, ← IsPrincipal.mem_iff_generator_dvd]
    exact Submodule.mem_map.mpr ⟨T.col j, rightCols H r c hz j, rfl⟩
  choose v hv using hdiv
  have hn : T 0 0 ≠ 0 := borderNonzero H r c hp
  rw [hv] at hn
  obtain ⟨hu0,hv0⟩ := mul_ne_zero_iff.mp hn
  have heq (i j : Fin (d+1)) : T i j = u i * v j := by
    have e : T.col j - v j • u = 0 := by
      apply determined H r c hp
      · change M *ᵥ _ = 0
        rw [mulVec_sub, mulVec_smul, hu, smul_zero, sub_zero]
        exact rightCols H r c hz j
      · change T 0 j - v j * u 0 = 0
        rw [hv, mul_comm, sub_self]
    have := congrFun (sub_eq_zero.mp e) i
    change T i j = v j * u i at this
    exact this.trans (mul_comm _ _)
  refine ⟨u, v, hu0, hv0, hu, ?_, heq⟩
  have hl : T 0 ᵥ* H.submatrix r id = 0 := leftRows H r c hz 0
  have ht : T 0 = u 0 • v := funext (heq 0)
  rw [ht, smul_vecMul] at hl
  exact (smul_eq_zero.mp hl).resolve_left hu0

private theorem maxCoord (u : Fin (d+1) → K[X]) (hu : u 0 ≠ 0) :
    ∃ i, u i ≠ 0 ∧ ∀ j, (u j).natDegree ≤ (u i).natDegree := by
  classical
  let s := Finset.univ.filter (fun j => u j ≠ 0)
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun j => (u j).natDegree) hs
  refine ⟨i, (Finset.mem_filter.mp hi).2, fun j => ?_⟩
  by_cases hj : u j = 0
  · simp [hj]
  exact hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

theorem degreePair (u v : Fin (d+1) → K[X]) (hu : u 0 ≠ 0) (hv : v 0 ≠ 0)
    (h : ∀ i j, (u i * v j).natDegree ≤ B) :
    ∃ r s, (∀ i, (u i).natDegree ≤ r) ∧ (∀ j, (v j).natDegree ≤ s) ∧ r + s ≤ B := by
  obtain ⟨i, hi, hi'⟩ := maxCoord u hu
  obtain ⟨j, hj, hj'⟩ := maxCoord v hv
  exact ⟨_, _, hi', hj', (natDegree_mul hi hj).symm.le.trans (h i j)⟩
end Quantum
