import Quantum.Qutrit
import Mathlib.Tactic.Ring
open Matrix
noncomputable section
namespace Quantum.Frame

/-- The h = 1/2 Weyl phase before and after the Fourier summation index changes
    from k to k-w. The calculation works in any commutative ring with a half. -/
theorem phase_match {K : Type*} [CommRing K] (h : K) (hh : 2*h=1)
    (x z y w i j k : K) :
    i*z + j*w + h*(x*z+y*w) - (j+y)*k =
      -j*(k-w) + (i+(k-w))*(h*(z-y)) + (i-(k-w))*(h*(z+y)) +
        h*((x+w)*(h*(z-y)) + (x-w)*(h*(z+y))) := by
  apply sub_eq_zero.mp
  calc
    _ = -(2*h-1)*(-h*w*y+h*x*z+i*z-k*y) := by ring
    _ = 0 := by rw [hh,sub_self,neg_zero,zero_mul]

theorem v_coordinates :
    ∀ x z y w : ZMod 3, VR *ᵥ ![x,z,y,w] = ![x+w,2*(z-y),x-w,2*(z+y)] := by
  decide +kernel

/-- A term records the two output basis indices and the exponent of ω.
    VD on the input ket |i,j⟩, before the overall 1/√3 normalization. -/
def vdTerm (i j : ZMod 3) (v : Slot 2 → ZMod 3) (k : ZMod 3) :=
  (i+v 0+k, i+v 0-k, i*v 1+j*v 3+2*(v 0*v 1+v 2*v 3)-(j+v 2)*k)

/-- DV on the same ket, using the output Weyl label. -/
def dvTerm (i j : ZMod 3) (u : Slot 2 → ZMod 3) (k : ZMod 3) :=
  (i+k+u 0, i-k+u 2, -j*k+(i+k)*u 1+(i-k)*u 3+2*(u 0*u 1+u 2*u 3))

theorem v_term (i j x z y w k : ZMod 3) :
    vdTerm i j ![x,z,y,w] k = dvTerm i j (VR *ᵥ ![x,z,y,w]) (k-w) := by
  rw [v_coordinates]
  change (i+x+k, i+x-k, i*z+j*w+2*(x*z+y*w)-(j+y)*k) =
    (i+(k-w)+(x+w),i-(k-w)+(x-w),-j*(k-w)+(i+(k-w))*(2*(z-y))+
      (i-(k-w))*(2*(z+y))+2*((x+w)*(2*(z-y))+(x-w)*(2*(z+y))))
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring)
    (phase_match 2 (by decide +kernel) x z y w i j k))

/-- Equality after any evaluation of a basis-index and phase triple in an
    additive commutative monoid. In particular the common normalization can
    be included in the evaluation. -/
theorem v_weyl {A : Type*} [AddCommMonoid A] (eval : ZMod 3 × ZMod 3 × ZMod 3 → A)
    (i j x z y w : ZMod 3) :
    ∑ k, eval (vdTerm i j ![x,z,y,w] k) =
    ∑ k, eval (dvTerm i j (VR *ᵥ ![x,z,y,w]) k) := by
  let e : ZMod 3 ≃ ZMod 3 :=
    ⟨fun k => k-w,fun k => k+w,fun k => sub_add_cancel k w,fun k => add_sub_cancel_right k w⟩
  rw [← Equiv.sum_comp e (fun k => eval (dvTerm i j (VR *ᵥ ![x,z,y,w]) k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [v_term]
  rfl
end Quantum.Frame
