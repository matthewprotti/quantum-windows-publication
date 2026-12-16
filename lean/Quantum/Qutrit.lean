import Quantum.Physical
import Mathlib.Algebra.Field.ZMod
open Matrix
noncomputable section
namespace Quantum.Frame
set_option maxHeartbeats 4000000

/-- Labels (x₁,z₁,x₂,z₂) for the backward gate of Section 9, ignoring phases. -/
def VR : Gate (ZMod 3) 2 := !![1,0,0,1; 0,2,1,0; 1,0,0,2; 0,2,2,0]
def VJ : Gate (ZMod 3) 2 := !![0,1,0,0; 2,0,0,0; 0,0,0,1; 0,0,2,0]
theorem v_form : CellForm VJ ∧ VRᵀ * VJ * VR = VJ := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · apply Matrix.ext; unfold Slot; simp only [Nat.reduceAdd, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]; decide +kernel
  · apply Matrix.ext; unfold Slot; simp only [Nat.reduceAdd, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]; decide +kernel
  · unfold Slot; simp only [Nat.reduceAdd, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]; decide +kernel
  · apply Matrix.ext; unfold Slot; simp only [Nat.reduceAdd, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]; decide +kernel

theorem v_perfect : Perfect VR := by
  intro x y h
  rcases h with ⟨rfl,hy⟩ | ⟨rfl,hx⟩
  · revert y
    decide +kernel
  · revert x
    decide +kernel

def labX : Fin 2 → ZMod 3 := ![1,0]
def labZ : Fin 2 → ZMod 3 := ![0,1]
theorem v_actions :
    VR *ᵥ Fin.append labZ labX = Fin.append (0 : Fin 2 → ZMod 3) labZ ∧
    VR *ᵥ Fin.append labX (0 : Fin 2 → ZMod 3) = Fin.append labX labX := by
  decide +kernel

def three (a : ℤ) : Chain (ZMod 3) 2 := fun z =>
  if z = a then labZ else if z = a+1 ∨ z = a+2 then labX else 0

theorem v_bond (a z : ℤ) (h : (z-a)%2 = 0) :
    VR *ᵥ bond (three a) z = bond (three (a+1)) z := by
  have zz (j : ℤ) : three j j = labZ := by simp [three]
  have xx (j t : ℤ) (hx : t = j+1 ∨ t = j+2) : three j t = labX := by
    rw [three, if_neg (by omega), if_pos hx]
  have oo (j t : ℤ) (ho : t < j ∨ j+2 < t) : three j t = 0 := by
    unfold three
    split_ifs <;> first | rfl | omega
  by_cases e : z = a
  · subst z
    rw [bond,bond,zz a,xx a (a+1) (by omega),oo (a+1) a (by omega),zz (a+1)]
    exact v_actions.1
  by_cases f : z = a+2
  · subst z
    rw [bond,bond,xx a (a+2) (by omega),oo a (a+2+1) (by omega),
      xx (a+1) (a+2) (by omega),xx (a+1) (a+2+1) (by omega)]
    exact v_actions.2
  have b (j : ℤ) (h0 : j = a ∨ j = a+1) : bond (three j) z = 0 := by
    have h1 : three j z = 0 := by unfold three; split_ifs <;> first | rfl | omega
    have h2 : three j (z+1) = 0 := by unfold three; split_ifs <;> first | rfl | omega
    rw [bond,h1,h2]
    funext i
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,Pi.zero_apply]
  rw [b a (Or.inl rfl), b (a+1) (Or.inr rfl),mulVec_zero]

theorem v_run (n : ℕ) : evolve VR (three 0) n = three n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evolve,ih,Int.natCast_succ]
    funext z i
    unfold physicalLayer
    split
    · rw [v_bond _ _ (by omega),bond,Fin.append_left]
    · rw [v_bond _ _ (by omega),bond,Fin.append_right]
      congr 2
      omega

theorem v_return (k : ℕ) : physicalReturn VR k k (three 0) := by
  intro z
  rw [v_run]
  simp only [three]
  split_ifs <;> first | rfl | omega

theorem v_nonzero : three 0 ≠ 0 := by
  intro h
  have e : (1 : ZMod 3) = 0 := congrFun (congrFun h 0) 1
  exact one_ne_zero e

theorem v_bounded : Bounded (three 0) := by
  refine ⟨0,2,?_⟩
  intro i h
  unfold three at h
  split_ifs at h <;> first | omega | contradiction

/-- Nonvacuous instantiation even for test times divisible by three. -/
theorem v_instance (k : ℕ) (hk : 0 < k) :
    ∃ r : Chain (ZMod 3) 2, r ≠ 0 ∧ Within 3 r ∧ physicalReturn VR k k r :=
  (physical_width (m := 1) VR VJ (three 0) v_form.1 v_form.2 v_perfect hk v_nonzero
    v_bounded (v_return k)).2
end Quantum.Frame
