import Quantum.Boundary
open Matrix
noncomputable section
namespace Quantum
variable {K : Type*} [Field K] {b : ℕ}
variable (A B C D : Block K b)

def pairGate (v : Site K b × Site K b) : Site K b × Site K b :=
  (A *ᵥ v.1 + B *ᵥ v.2, C *ᵥ v.1 + D *ᵥ v.2)

def stepLin : Triple K b →ₗ[K] Triple K b where
  toFun := step A C D
  map_add' x y := by
    simp only [step, Prod.fst_add, Prod.snd_add, mulVec_add, Prod.mk_add_mk]
    rw [add_add_add_comm]
  map_smul' s x := by
    simp only [step, Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_add,
      Prod.smul_mk, RingHom.id_apply]

def outLin : Triple K b →ₗ[K] Site K b where
  toFun := out A B
  map_add' x y := by
    simp only [out, Prod.fst_add, Prod.snd_add, mulVec_add]
    rw [add_add_add_comm]
  map_smul' s x := by
    simp only [out, Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_add, RingHom.id_apply]

def permanent : Submodule K (Triple K b) :=
  ⨅ j : ℕ, LinearMap.ker ((outLin A B).comp (stepLin A C D ^ j))

theorem mem_permanent (q : Triple K b) :
    q ∈ permanent A B C D ↔ ∀ j : ℕ, out A B ((step A C D)^[j] q) = 0 := by
  simp only [permanent, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
    Module.End.pow_apply]
  rfl

theorem step_closed (q : Triple K b) (hq : q ∈ permanent A B C D) :
    stepLin A C D q ∈ permanent A B C D := by
  rw [mem_permanent] at *
  intro j
  exact hq (j+1)

theorem step_bijective (hg : Function.Injective (pairGate A B C D)) (hc : IsUnit C) :
    Function.Bijective ((stepLin A C D).restrict (p := permanent A B C D)
      (step_closed A B C D)) := by
  have hinj : Function.Injective ((stepLin A C D).restrict (p := permanent A B C D)
      (step_closed A B C D)) := by
    intro q r e
    have hq : out A B q.val = 0 := (mem_permanent A B C D _).mp q.property 0
    have hr : out A B r.val = 0 := (mem_permanent A B C D _).mp r.property 0
    have h : step A C D q.val = step A C D r.val := congrArg Subtype.val e
    have hxy := hg (a₁ := (q.val.1, q.val.2.1)) (a₂ := (r.val.1, r.val.2.1))
      (Prod.ext (hq.trans hr.symm) (congrArg Prod.fst h))
    have hw : q.val.2.2 = r.val.2.2 :=
      mulVec_injective_of_isUnit hc (congrArg (fun t => t.2.2) h)
    have hx := congrArg Prod.fst hxy
    have hy := congrArg Prod.snd hxy
    exact Subtype.ext (Prod.ext hx (Prod.ext hy hw))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- This addresses the moving triple, with no finiteness assumption on K. -/
theorem predecessor (hg : Function.Injective (pairGate A B C D))
    (ha : IsUnit A) (hc : IsUnit C) (q : Triple K b) (h : quiet A B C D q (b+2)) :
    ∃ r : Triple K b, step A C D r = q ∧
      ∀ j : ℕ, out A B ((step A C D)^[j] r) = 0 := by
  obtain ⟨T,hT⟩ := ha.exists_left_inv
  have hu : C * T * A = (1:K) • C := by rw [mul_assoc,hT,mul_one,one_smul]
  have hp := (mem_permanent A B C D _).mpr (quiet_forever A B C D _ hu q h)
  obtain ⟨r, hr⟩ := (step_bijective A B C D hg hc).2 ⟨q,hp⟩
  exact ⟨r.val, congrArg Subtype.val hr, (mem_permanent A B C D _).mp r.property⟩
end Quantum
