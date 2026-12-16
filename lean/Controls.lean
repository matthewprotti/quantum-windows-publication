import Quantum
open Quantum Matrix

-- Delete one of the four observation terms. The resulting certificate is false.
example : ¬ ({ IntegerF with J0 := 0 } : Witness).Valid := by
  intro h
  have hh := h.2.2.2.2.2.2.2
  revert hh
  decide +kernel
-- The b=1 label really changes under the permutation.
example : -(1 : ZMod 3) ≠ 1 := by decide +kernel

open Quantum.Frame
-- At the one-period test time the opposite sign or a stationary return must fail.
example : ¬ physicalReturn VR 1 (-1) (three 0) := by
  intro h
  have e := congrFun (h 2) 1
  rw [v_run] at e
  exact one_ne_zero (show (1 : ZMod 3) = 0 from e)

example : ¬ physicalReturn VR 1 0 (three 0) := by
  intro h
  have e := congrFun (h 0) 1
  rw [v_run] at e
  exact zero_ne_one (show (0 : ZMod 3) = 1 from e)
