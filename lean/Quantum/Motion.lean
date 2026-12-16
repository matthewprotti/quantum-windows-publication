import Quantum.Pack
import Quantum.Width
noncomputable section
open Matrix Polynomial
namespace Quantum.Frame
variable {K : Type*} [Field K] {b m : ℕ}

variable {a : ℤ} {q : Chain K b} {v : Word K b}

theorem Packs.action (h : Packs a q v) (S : Gate K b) (j : ℕ) (i : Slot b) :
    (S *ᵥ bond q (a+2*(j:ℤ))) i = ((constMat S *ᵥ v) i).coeff j := by
  rw [constant_action]
  simp only [finsetSum_coeff, coeff_C_mul, mulVec, dotProduct, h.2]

theorem Packs.one_layer (h : Packs a q v) (S : Gate K b) (n : ℕ) (ha : (a+n)%2=0) :
    Packs (a-1) (applyLayer S n q) (W S *ᵥ v) := by
  constructor
  · intro z hz
    funext i
    unfold applyLayer
    split
    · rw [bond_zero q z (h.1 _ (by omega)) (h.1 _ (by omega)), mulVec_zero]
      rfl
    · rw [bond_zero q (z-1) (h.1 _ (by omega)) (h.1 _ (by omega)), mulVec_zero]
      rfl
  intro j i
  cases i using Fin.addCases with
  | left i =>
    have hi : early (Fin.castAdd b i) := i.isLt
    rw [bond, Fin.append_left, applyLayer, if_neg (by omega), layer, delay, if_pos hi]
    cases j with
    | zero =>
      rw [coeff_X_mul_zero, bond_zero q _ (h.1 _ (by omega)) (h.1 _ (by omega)), mulVec_zero]
      rfl
    | succ j =>
      rw [coeff_X_mul, show a-1+2*(↑(j+1):ℤ)-1 = a+2*(j:ℤ) by omega, h.action]
  | right i =>
    have hi : ¬early (Fin.natAdd b i) := by simp [early]
    rw [bond, Fin.append_right, applyLayer, if_pos (by omega), layer, delay, if_neg hi, one_mul]
    rw [show a-1+2*(j:ℤ)+1 = a+2*(j:ℤ) by omega, h.action]

theorem Packs.motion (h : Packs a q v) (S : Gate K b) (ha : a%2=0) (n : ℕ) :
    Packs (a-n) (circuit S q n) ((W S ^ n) *ᵥ v) := by
  induction n with
  | zero => simpa [circuit]
  | succ n ih =>
    rw [circuit, pow_succ', ← mulVec_mulVec, show a-(↑(n+1):ℤ) = a-n-1 by omega]
    exact ih.one_layer S n (by omega)

theorem Packs.pad (h : Packs a q v) : Packs (a-2) q ((X : K[X]) • v) := by
  refine ⟨fun z hz => h.1 z (by omega),?_⟩
  intro j i
  rw [Pi.smul_apply, smul_eq_mul]
  cases j with
  | zero =>
    rw [coeff_X_mul_zero, bond_zero q _ (h.1 _ (by omega)) (h.1 _ (by omega))]
    rfl
  | succ j =>
    rw [coeff_X_mul, show a-2+2*(↑(j+1):ℤ) = a+2*(j:ℤ) by omega, h.2]

theorem Packs.pad_many (h : Packs a q v) (n : ℕ) :
    Packs (a-2*n) q ((X : K[X]) ^ n • v) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_smul, show a-2*(↑(n+1):ℤ) = a-2*n-2 by omega]
    exact ih.pad

theorem Packs.translate (h : Packs a q v) (t : ℕ) :
    Packs (a-2*t) (fun z => q (z+2*t)) v := by
  refine ⟨fun z hz => h.1 _ (by omega),?_⟩
  intro j i
  unfold bond
  dsimp
  rw [show a-2*t+2*(j:ℤ)+2*t = a+2*j by omega,
    show a-2*t+2*(j:ℤ)+1+2*t = a+2*j+1 by omega]
  exact h.2 j i

theorem Packs.to_return (h : Packs a q v) (S : Gate K b) (ha : a%2=0)
    {k t : ℕ} (hr : Returns S k (-(t:ℤ)) q) : Travels S k t v := by
  have he : circuit S q (2*k) = fun z => q (z+2*t) := by
    funext z
    rw [hr]
    congr 1
    omega
  have hp := (h.motion S ha (2*k)).pad_many t
  rw [he, show a-(↑(2*k):ℤ)-2*t = a-2*t-2*k by omega] at hp
  exact hp.same_word ((h.translate t).pad_many k)

theorem left_chain (S J : Gate K (2*m)) {k t : ℕ} (q : Chain K (2*m))
    (hk : 0 < k) (hq : q ≠ 0) (hb : Bounded q) (hc : Compatible S J)
    (hs : Lower S) (hr : Returns S k (-(t:ℤ)) q) :
    t=k ∧ ∃ r : Chain K (2*m), r ≠ 0 ∧ Within (2*m+1) r ∧ Returns S k (-(t:ℤ)) r := by
  obtain ⟨a,v,ha,h⟩ := pack_bounded hb
  obtain ⟨e,u,hu,hf,he⟩ :=
    oriented_width S J v hk (h.nonzero.mp hq) hc hs (h.to_return S ha hr)
  subst t
  refine ⟨rfl,unpack u,(unpack_packs u).nonzero.mpr hu,short_unpack hf,?_⟩
  have hp := (unpack_packs u).motion S (by norm_num) (2*k)
  rw [he, show (0:ℤ)-↑(2*k) = 0-2*k by omega] at hp
  have hq' := hp.same_chain ((unpack_packs u).translate k)
  intro z
  simpa only [mul_neg, sub_neg_eq_add] using congrFun hq' z
end Quantum.Frame
