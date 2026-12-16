import Quantum.Chain
import Quantum.Slot
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}

def Packs (a : ℤ) (q : Chain K b) (v : Word K b) : Prop :=
  (∀ z, z < a → q z = 0) ∧
  ∀ j : ℕ, ∀ i, bond q (a+2*(j:ℤ)) i = (v i).coeff j

variable {a : ℤ} {q r : Chain K b} {u v : Word K b}

theorem Packs.even (h : Packs a q v) (j : ℕ) (i : Fin b) :
    q (a+2*(j:ℤ)) i = (v (Fin.castAdd b i)).coeff j := by
  simpa only [bond, Fin.append_left] using h.2 j (Fin.castAdd b i)

theorem Packs.odd (h : Packs a q v) (j : ℕ) (i : Fin b) :
    q (a+2*(j:ℤ)+1) i = (v (Fin.natAdd b i)).coeff j := by
  simpa only [bond, Fin.append_right] using h.2 j (Fin.natAdd b i)

theorem Packs.same_word (h : Packs a q u) (g : Packs a q v) : u = v := by
  funext i
  exact Polynomial.ext fun j => (h.2 j i).symm.trans (g.2 j i)

theorem Packs.same_chain (h : Packs a q v) (g : Packs a r v) : q = r := by
  funext z i
  by_cases hz : z < a
  · rw [h.1 _ hz, g.1 _ hz]
  let j := ((z-a)/2).toNat
  have he : z = a+2*(j:ℤ) ∨ z = a+2*(j:ℤ)+1 := by unfold j; omega
  rcases he with he|he
  · rw [he, h.even, g.even]
  · rw [he, h.odd, g.odd]

theorem zero_packs (a : ℤ) : Packs a (0 : Chain K b) 0 := by
  refine ⟨fun _ _ => rfl, fun j i => ?_⟩
  cases i using Fin.addCases <;> simp only [bond, Fin.append_left, Fin.append_right, Pi.zero_apply, coeff_zero]

theorem Packs.nonzero (h : Packs a q v) : q ≠ 0 ↔ v ≠ 0 := by
  constructor
  · intro hq he
    subst v
    exact hq (h.same_chain (zero_packs a))
  · intro hv he
    subst q
    exact hv (h.same_word (zero_packs a))

theorem bond_zero (q : Chain K b) (z : ℤ) (h : q z = 0) (h' : q (z+1) = 0) :
    bond q z = 0 := by
  funext i
  cases i using Fin.addCases <;> simp only [bond, Fin.append_left, Fin.append_right,h,h',Pi.zero_apply]

theorem pack_bounded (h : Bounded q) : ∃ a : ℤ, ∃ v : Word K b, a % 2 = 0 ∧ Packs a q v := by
  obtain ⟨lo,hi,hb⟩ := h
  let a := lo-lo%2
  let d := (hi-a).toNat + 1
  let v : Word K b := fun i =>
    ∑ j ∈ Finset.range d, monomial j (bond q (a+2*(j:ℤ)) i)
  refine ⟨a,v,by unfold a; omega,?_,?_⟩
  · intro z hz
    by_contra hn
    have := (hb z hn).1
    unfold a at hz
    omega
  intro j i
  simp only [v, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split
  · rfl
  · next hj =>
    have hc (z : ℤ) (hz : hi < z) : q z = 0 := by
      by_contra hn
      exact (not_lt.mpr (hb z hn).2) hz
    unfold d at hj
    rw [bond_zero q _ (hc _ (by omega)) (hc _ (by omega))]
    rfl

def unpack (v : Word K b) : Chain K b := fun z i =>
  if z < 0 then 0 else if z % 2 = 0 then (v (Fin.castAdd b i)).coeff (z/2).toNat
  else (v (Fin.natAdd b i)).coeff (z/2).toNat

theorem unpack_packs (v : Word K b) : Packs 0 (unpack v) v := by
  constructor
  · intro z hz
    funext i
    simp [unpack,hz]
  intro j i
  cases i using Fin.addCases with
  | left i =>
    simp only [bond,Fin.append_left,unpack]
    rw [if_neg (by omega), if_pos (by omega), show ((0+2*(j:ℤ))/2).toNat = j by omega]
  | right i =>
    simp only [bond,Fin.append_right,unpack]
    rw [if_neg (by omega), if_neg (by omega), show ((0+2*(j:ℤ)+1)/2).toNat = j by omega]

theorem short_unpack (hf : Fits m v) : Within (2*m+1) (unpack v) := by
  refine ⟨1,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  simp only [unpack, Pi.zero_apply] at hi
  split at hi
  · exact (hi rfl).elim
  split at hi
  · have h := hf _ _ hi
    simp [pos,side,early] at h
    omega
  · have h := hf _ _ hi
    simp [pos,side,early] at h
    omega
end Quantum.Frame
