# Lean supplement · v0.4

## The result to inspect

Read [Quantum/Brickwork.lean](Quantum/Brickwork.lean), the final declaration in [Quantum/Physical.lean](Quantum/Physical.lean), and the expanded consumer in [Audit.lean](Audit.lean). The public theorem is `Quantum.Frame.physical_width`. Its statement has no polynomial symbol, eigenvalue hypothesis, upper speed bound, a priori bound on the initial span, or assumption that the characteristic is coprime to the period.

The coefficient field K is arbitrary. A site has 2m coordinates. The chain is a function on the integers. A layer updates all pairs with left endpoint of the same parity as the layer number, beginning with the even bonds. The same ordered gate R acts in every layer. The gate-level assumptions are as follows.

- The supplied form J squares to −I, is invariant under site exchange and has zero off-site blocks. The paper uses the direct sum of two equal standard symplectic forms.
- The ordinary column identity is Rᵀ J R = J. A nonzero input on just one leg has nonzero outputs on both legs. This tests all four square blocks for injectivity.
- The input is a nonzero chain with bounded support. For k > 0 and signed integer j, its time-2k value at site z equals its initial value at z − 2j.

The conclusion is |j| = k and the existence of a nonzero chain over K supported in some interval [a, a + 2m + 1) with the very same return condition. The new chain need not lie inside the original interval. This gives existence rather than an algorithm to minimize the period or find an encoder.

## Proof map

All filenames in this table are relative to `Quantum/`. The root file imports the complete proof project.

| File or group | What the checker verifies |
| --- | --- |
| `Brickwork`, `Physical` | Ordinary gate and cell form, passage to output order (right, left), both lower-block hypotheses, equality of the two real-space dynamics. The inverse of the standard cell form equals its negative, so the sign in the reciprocal construction only rescales the vector. |
| `Chain`, `Pack`, `Motion`, `Spatial` | Bounded integer-site words, packing relative to an even origin, exact layer action, origin shifts, unpacking, reflection about 1/2 and restoration of the signed return. |
| `Frame`, `Speed` | For oriented cell displacement −t, X^t W^(2k)v = X^k v. If t < k, W(0) is injective on its image, so each layer can be divided by X on the solution space. If t > k, divisibility is immediate. Either strict inequality forces all coefficients to vanish. |
| `Split`, `Width` | Pass to an algebraic closure. Factor x^(2k) − 1 with multiplicity. Singularity of one factor suffices. No diagonalization is assumed. |
| `Defs`, `Pivot`, `Border`, `Factors`, `Minors`, `Degree` | Arbitrary-corank polynomial minor bound via a bordered minor and adjugate factorization. One of the two sides has a short vector. This is a direct alternative to the compound-matrix proof in the paper. |
| `Slot`, `Reciprocal`, `Short` | Row budget 2m, conversion of a left eigenvector by fixed-degree reversal, reciprocal eigenvalue, missing first site and the exact span bound. |
| `Projection`, `Width` | Power first. A linear functional takes one nonzero coefficient to one and projects the return identity to K without adding occupied positions. |
| `Qutrit`, `Phases` | The concrete qutrit gate satisfies the label assumptions. The ZXX word translates one site every layer. The theorem applies at any positive test time. For the local Weyl action, `v_weyl` proves equality of two finite sums under any evaluation of the output indices and phase exponent. |
| `Observe`, `Boundary`, `Predecessor` | Finite observability, indefinite continuation and existence of a predecessor on the persistent aligned-triple space. |
| `Witness`, `Examples` | Six concrete certificates for exclusion of a nonzero triple with six aligned cancellations, including either orientation, permitted characteristic and nonzero common scale. The printed determinants are checked separately. |
| `Edges` | A weighted monomial noncancellation result under stated coefficient hypotheses and two finite-field identities for the transfer. |

## Reproduce from this directory

Use the pinned Lean 4.33.1 toolchain, Git, Bash and Python 3. Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. The supplied Lake manifest fixes the upstream revisions. From a new extraction the cache command obtains dependencies and the relevant compiled Mathlib imports. It can be omitted when building dependencies locally.

    lake exe cache get Mathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean Mathlib/LinearAlgebra/Matrix/Rank.lean Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean Mathlib/RingTheory/Localization/FractionRing.lean Mathlib/Algebra/Polynomial/FieldDivision.lean Mathlib/Tactic/Ring.lean Mathlib/Data/ZMod/Basic.lean Mathlib/Algebra/Field/ZMod.lean Mathlib/Algebra/Polynomial/Reverse.lean Mathlib/FieldTheory/IsAlgClosed/AlgebraicClosure.lean Mathlib/LinearAlgebra/Dual/Lemmas.lean
    FULL_FRESH=1 bash verify.sh

With `bash verify.sh` alone, the script omits the empty-environment pass. Both modes compile the whole project, check frozen statement prints and hashes, typecheck independent consumers and controls, audit every public named theorem and run the per-module replayer sequentially. The receipts directory printed by the script is temporary. The full replay imports the root with all its dependencies into an empty Lean kernel environment. Allow several minutes. Both modes use Lean's own kernel.

## What to trust and what to check

- `Contract.lean` and `CONTRACT.md` preserve the original algebraic specifications. `FrameSpec.lean`, `ChainSpec.lean` and `PhysicalSpec.lean` print the successive mathematical interfaces with explicit arguments. Their hashes and printouts are in `receipts/`. They were frozen at the respective stages of development. These controls guard against statement drift. They do not prove that a formal definition captures the intended physics.
- `Audit.lean` checks the named statements and an expanded integer-site formulation. The count of 125 covers public named project theorems. Private lemmas are checked with their modules. The maximum allowed dependency set is `propext`, `Classical.choice` and `Quot.sound`. The source scan rejects admissions, added axioms and native evaluation shortcuts. Finite calculations use kernel reduction.
- `Controls.lean` rejects a damaged integer certificate, distinguishes the two signs in characteristic three, and rejects stationary and opposite-direction returns of the ZXX example at one period. `Observe.lean` includes a nilpotent-shift counterexample to shortening the observation horizon.
- Local builds used snapshots of the pinned dependencies via Lake path overrides and the Mathlib cache. The archive ships standard Git pins. A first network checkout through those Git URLs was not exercised. The two-build comparison covers 28 project modules and the import root. Digests are for the tested environment. There is no claim of bitwise identity across platforms.
- The physical interpretation of the symplectic representation, the complex Hilbert-space model, the global endpoint analysis, the full trace criterion, the quantum-recovery and entanglement-breaking arguments and the finite classification are separate obligations. In particular, the antecedent of the aligned-triple theorem still has to be reached from a general four-site support.

## Next formal target

Start with Lemma 4.1. Represent the extremal occupied active bonds of a bounded nonzero chain. Prove irreversible expansion after exposure, then treat the singleton, separated, and adjacent-bond cases. In the unique surviving adjacent case, extract at least n − 2 aligned cancellations after the first layer, allowing reflection. Connect this extraction to `Quantum.predecessor` using the very same gate and recover the original word by injectivity. That connection would extend the existing proof of triple dynamics to arbitrary initially gapped inputs.

After building, run `lake env python3 -B check_consumers.py` to repeat the five altered-statement tests against the compiled result. A different signature should fail to typecheck with the unchanged proof.
