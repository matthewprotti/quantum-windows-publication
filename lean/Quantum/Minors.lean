import Quantum.Factors
open Matrix Polynomial
namespace Quantum
variable {K : Type*} [Field K] {N d B : ℕ}

/-- Insert zeros outside the selected coordinates. -/
private theorem pad (H : Matrix (Fin N) (Fin N) K[X]) (c : Fin (d+1) ↪ Fin N)
    (u : Fin (d+1) → K[X]) (hu : u 0 ≠ 0) (h : H.submatrix id c *ᵥ u = 0)
    (hb : ∀ i, (u i).natDegree ≤ B) :
    ∃ w : Fin N → K[X], w ≠ 0 ∧ H *ᵥ w = 0 ∧ ∀ i, (w i).natDegree ≤ B := by
  let w := Function.extend (⇑c) u (0 : Fin N → K[X])
  have he (i) : w (c i) = u i := c.injective.extend_apply _ _ _
  have hz (j) (hj : j ∉ Set.range (⇑c)) : w j = 0 := Function.extend_apply' (f := ⇑c) u (0 : Fin N → K[X]) j hj
  refine ⟨w, ?_, ?_, ?_⟩
  · intro heq
    exact hu ((he 0).symm.trans (congrFun heq (c 0)))
  · funext i
    refine Eq.trans ?_ (congrFun h i)
    symm
    change (∑ j, H i (c j) * u j) = ∑ k, H i k * w k
    apply Fintype.sum_of_injective c c.injective
    · intro j hj
      rw [hz j hj, mul_zero]
    · intro j
      rw [he]
  · intro i
    by_cases hi : i ∈ Set.range (⇑c)
    · obtain ⟨j,rfl⟩ := hi
      rw [he]
      exact hb j
    · simp [hz i hi]

/-- Lemma 2.3. No assumption that the original matrix has corank one.
Only the selected border is used in the adjugate calculation. -/
theorem maximal_minor (H : Matrix (Fin N) (Fin N) K[X]) (hlt : d < N)
    (hr : (H.map (algebraMap K[X] (FractionRing K[X]))).rank = d)
    (hb : minorBound H d B) : shortPair H B := by
  obtain ⟨r, c, hp⟩ := pivot H hlt hr
  obtain ⟨u,v,hu,hv,hR,hL,he⟩ := factors H r c hp (vanish H hr)
  have hprod (i j) : (u i * v j).natDegree ≤ B := by
    rw [← he]
    exact borderDegree H r c hb i j
  obtain ⟨a,b,ha,hb',hs⟩ := degreePair u v hu hv hprod
  obtain ⟨x,hx,hx',dx⟩ := pad H c u hu hR ha
  rw [← mulVec_transpose, transpose_submatrix] at hL
  obtain ⟨y,hy,hy',dy⟩ := pad Hᵀ r v hv hL hb'
  rw [mulVec_transpose] at hy'
  exact ⟨x,y,a,b,hx,hy,hx',hy',dx,dy,hs⟩
end Quantum
