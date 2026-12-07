# Lean 4 proof of the unrestricted memory law

This folder contains a Lean 4 proof of three statements from the paper

> Stepan Tretiakov, *A Cubic Memory Law for Dynamical Systems* (2026).

Lean is a proof assistant. It accepts a proof only when every step follows from the definitions and from results already proved. The proofs here start from the definitions of Section 2 of the paper, which are written out in [Model.lean](PredictiveMemory/Model.lean).

## What is proved

| In the paper | Lean theorem | File |
| --- | --- | --- |
| Theorem A (Unrestricted memory law), all four bounds | `theoremA_proved : TheoremA` | [TheoremA.lean](PredictiveMemory/TheoremA.lean) |
| Proposition 1.1 (Two-state separation) | `twoState_every_fixed_c : TwoStateClause` | [Separation.lean](PredictiveMemory/Separation.lean) |
| The fixed fractions of the peak output, 1/2048 at a handoff and 1/32 for a simulator (Section 1 after Proposition 1.1, and "A fixed fraction of the output" in Section 3) | `twoState_fixedRatio : FixedRatioClause` | [Separation.lean](PredictiveMemory/Separation.lean) |
| Proposition 2.1 | `orders_bounded_by_population`, `staticFeasible_zero_iff_constant` | [FiniteOrders.lean](PredictiveMemory/FiniteOrders.lean), [Consequences.lean](PredictiveMemory/Consequences.lean) |

All names are in the namespace `PredictiveMemory`. The statements `TheoremA`, `TwoStateClause` and `FixedRatioClause` are defined in [Statements.lean](PredictiveMemory/Statements.lean).

## What is not proved

- **Theorem B (Cubic memory law).** It is neither stated nor proved in this project.
- **The bound (3.6)**, Q₂(ε) ≥ c√L, and the estimate B ≤ exp(C_H m) in Lemma 3.1 on which it rests. `exists_delay_kernel` proves that kernels with an arbitrarily small first moment about H exist. That is the part of Lemma 3.1 which Proposition 1.1 uses.
- **Proposition A.1** on linear systems.
- **The proofs in the appendices as they are written.** Lean proves the statements above, in places by a different route. See "How the proof goes" below.

## Reading the statements

Lean checks the proofs. What a reader has to check is that the statements say what the paper says. They take about 250 lines: [Model.lean](PredictiveMemory/Model.lean) defines the class and the two orders, and [Statements.lean](PredictiveMemory/Statements.lean) states the theorems. The Lean names follow an earlier draft of the paper. This table translates them.

| Paper | Lean |
| --- | --- |
| state cube K, input cube U | `cube n`, `Control m` |
| input; past up to the handoff time T | `Input m`; `Past m T` |
| distance between two pasts | `pastDist` |
| unit | `NormalizedUnit n m` |
| population in the class E_{n,m} | `Ensemble n m`, called the plant |
| output y; output Y_P(a,v;t) after a handoff | `output`; `cutOutput` |
| handoff time T | `T`, called the cut |
| encoder E_T and decoder D; the list handed over | `E` and `D` in `StaticFeasible`; `E T a`, called the code |
| handoff order s_ε(P) | `staticOrder P ε` |
| simulator with a list of r numbers | `Predictor r m` |
| online order r_ε(P) | `onlineOrder P ε` |
| S_{n,m}(ε), R_{n,m}(ε) | `staticSup n m ε`, `onlineSup n m ε` |
| L = log(1/ε); L^(n/(2n+1)) | `digits ε`; `benchmark n ε` |
| peak output | `IsPeak P ρ` |

Four choices in `Model.lean` are worth knowing before comparing it with Section 2.

1. **Fields are total functions.** A unit's fields and readout are functions on all of ℝⁿ. Only their values on the cube matter. There they must agree with a function that is holomorphic on the complex neighbourhood of radius 1/4 and bounded by 20 (`HasNormalizedExtension`), and a solution that starts in the cube never leaves it (`invariant`).
2. **Solutions are data.** A unit carries a solution of the integral equation from every point of the cube under every input (`trajectory`, `solves`), where the paper derives its existence. Invariance and contraction are required of every solution, so the one supplied is the only one.
3. **The decoder does not see the handoff time.** The encoder is a family `E T`, continuous in `pastDist` for each `T` separately. The decoder `D q v t` receives the list, the future and the elapsed time. For each future and elapsed time it must be continuous in `q` on `attainable E`, the set of all lists that occur over all handoff times and pasts.
4. **Orders may be infinite.** `staticOrder` and `onlineOrder` take values in ℕ ∪ {∞}, with ∞ when no list length works. `TheoremA` asserts, through `LogBetween`, that both worst-case orders are finite.

Theorem A reads as follows in Lean.

```lean
def TheoremA : Prop :=
  (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ δ < 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < δ →
        LogBetween (staticSup n m ε) (c * benchmark n ε) (C * benchmark n ε) ∧
        LogBetween (onlineSup n m ε) (c * benchmark n ε) (C * benchmark n ε)) ∧
  ∀ n : ℕ, 1 ≤ n → ScalarLower n
```

The second clause, `ScalarLower n`, is the last sentence of Theorem A. For every sufficiently small ε it gives one population with a single input channel whose handoff order and online order both satisfy the lower bound. This is slightly more than the paper states.

## How the proof goes

**Upper bounds (Appendices C and D).** Over a short block of time the flow of every unit is expanded in iterated integrals of the input, for every measurable input. The simulator's list holds a matrix for each block. Its entries depend only on the input, and each unit enters only through its own coefficients in the readout. Three banks of such matrices record staggered windows, with one shared clock, continuous gates and a continuous readout. The estimates cover partial blocks, repeated resets and the first window from rest. According to the review in [AUDIT.md](AUDIT.md), the Lean proof counts the entries of this matrix less economically than the paper does in Appendix C and obtains the same exponent n/(2n+1). [Expansion](PredictiveMemory/UpperFliess.lean) · [Count](PredictiveMemory/UpperJetCount.lean) · [Block scheme](PredictiveMemory/UpperScheme.lean) · [Simulator](PredictiveMemory/UpperOnline.lean) · [Rate](PredictiveMemory/UpperRate.lean)

**Lower bounds (Appendices E and F).** As in the paper, the population has one unit for every assignment of d signs, all of the same weight. A fixed pulse schedule with variable amplitudes writes the joint state, and short pulse programs read it. The last step differs from the paper's. The paper moves the amplitudes along a sphere and bounds the gap between the two outputs by Taylor's theorem. The Lean proof uses a quantitative inverse function theorem. It finds pasts, continuous in the target, that bring the joint state exactly to every point of a small ball at one handoff time (`LowerFamily.WritableBall`). It then applies the Borsuk–Ulam theorem on a sphere in that ball and reads the two opposite states with one common future (`LowerFamily.sphere_of_ball`, `ObservableSphere.order_lower`). Taking the mean of the outputs contributes the factor 1/N. [Population](PredictiveMemory/LowerFamilyPopulation.lean) · [Pulse recovery](PredictiveMemory/LowerFamilyProbes.lean) · [Readout](PredictiveMemory/LowerPhysicalProbes.lean) · [Writer](PredictiveMemory/LowerPhysicalWrite.lean) · [Reaching the ball](PredictiveMemory/LowerWritable.lean) · [Sphere and output gap](PredictiveMemory/LowerFamilySphere.lean) · [Dimension bound](PredictiveMemory/ObservableSphere.lean) · [Assembly](PredictiveMemory/LowerFinalAssembly.lean)

**Two-state separation (Section 3).** The bilinear population, its exact response, the handoff error γ(H+μ) and the peak γ are in [Population.lean](PredictiveMemory/Population.lean), [Handoff.lean](PredictiveMemory/Handoff.lean) and [Peak.lean](PredictiveMemory/Peak.lean). For a simulator with fewer than d numbers, `collision_for_kernel` produces two inputs from rest, with a common read in each round, that lead to equal final simulator states and to outputs that differ by more than γ/8 at time one. The simulator may be unstable, and no bound on its field enters. The kernel is obtained differently from Appendix B. Finite sums of exponentials are dense in a real L² space, by a uniqueness property of Laplace transforms. Squaring such a sum and normalizing it gives a nonnegative kernel of integral one with a small first moment about H (`exists_delay_kernel` in [Kernel.lean](PredictiveMemory/Kernel.lean)). This argument gives no bound on the coefficients, which is why (3.6) is not proved here.

## Checking the proof

You need [elan](https://github.com/leanprover/elan), which installs the Lean version named in `lean-toolchain` (4.28.0). From this folder run

```sh
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

The first command downloads Mathlib's compiled files for the pinned commit. The second compiles the three Borsuk–Ulam modules and the 160 modules of this project from source. The third prints, for each main theorem, the axioms its proof depends on. The output should equal [AXIOMS.txt](AXIOMS.txt). Every theorem listed there depends only on `propext`, `Classical.choice` and `Quot.sound`, the three axioms of Lean's classical logic. A proof with a gap would show `sorryAx` in this list.

For a second check of the compiled proofs, run

```sh
lake env leanchecker
```

It passes every declaration of the project to Lean's kernel again and prints nothing when all are accepted. It is slower than the build and prints nothing while it runs.

Do not run `lake update`. It would replace the pinned versions of the libraries.

## What the proof depends on

- **Lean 4**, version 4.28.0. L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, Automated Deduction – CADE 28, Springer, 2021, pp. 625–635.
- **Mathlib**, at commit `8f9d9cf`. The mathlib Community, *The Lean mathematical library*, Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), pp. 367–381.
- **The Borsuk–Ulam theorem**, which is not in Mathlib. It comes from Mario Ullrich's library [Lean-ContMeasurements](https://github.com/mario-ullrich/Lean-ContMeasurements) at commit `afa4974`, released under the Apache 2.0 license. This project compiles three of its files unmodified: `GridSimplex.lean`, `Tucker.lean` and `BorsukUlam.lean` in `BasicResults/`. They prove the theorem from Tucker's lemma. The form used here, in [ReplayTopology.lean](PredictiveMemory/ReplayTopology.lean), says that a continuous odd map from the unit sphere of ℝᵐ to ℝᵏ with k < m has a zero.

`lakefile.toml` and `lake-manifest.json` give the full commit of each library, including those that Mathlib itself needs.

## How this was written and checked

The Lean code was written with OpenAI Codex on 4 December 2026. A separate Codex review, which had not written the definitions, translated `Model.lean` and `Statements.lean` back into mathematics and compared them clause by clause with the paper. Its record is [AUDIT.md](AUDIT.md).

On 5 December 2026 the checks above were repeated independently with Anthropic Claude. Everything outside Mathlib was recompiled from source: the 160 modules of this project and the three Borsuk–Ulam modules. The axiom report was identical to `AXIOMS.txt`, and `leanchecker` accepted all 163 modules. The sources contain no `sorry`, no added axiom and no `native_decide`. Claude also compared `Model.lean` and `Statements.lean` with Sections 1 and 2 of the paper and found that they agree.

On 6 December 2026 three definitions were removed from `Statements.lean`: `conditionalSup`, `CubicClause` and `TheoremB`. They stated an earlier form of Theorem B without proof, and nothing used them. One comment was corrected. The project was then rebuilt with the official Lean 4.28.0 release, checked against its published SHA-256, and the axiom report was again identical to `AXIOMS.txt`. The `leanchecker` run was not repeated after this change.

The proofs themselves, about 16,600 lines, are checked by Lean's kernel. They have not been reviewed line by line. The README of the Borsuk–Ulam library says that its Lean proofs were produced with AI assistance. The same kernel and axiom checks cover them.

## Files

`PredictiveMemory/` has 159 files.

- `Model.lean` and `Statements.lean` hold the definitions and the statements.
- The 30 files `Upper*.lean` prove the upper bounds of Theorem A.
- The 93 files `Lower*.lean`, with `AdaptiveGram.lean`, `InputChannels.lean` and `ObservableSphere.lean`, prove the lower bounds of Theorem A.
- `TheoremAAssembly.lean`, `TheoremAProgress.lean` and `TheoremA.lean` combine them.
- The remaining files hold general facts about solutions under measurable inputs, Proposition 2.1 and the two-state separation of Section 3, which ends in `Separation.lean`.

At the top level, `AxiomAudit.lean` asks Lean for the axioms behind each main theorem and `AXIOMS.txt` is its expected output.
