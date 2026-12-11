# Lean 4 proofs of predictive memory bounds

This folder formalizes results from

> Stepan Tretiakov, *A Cubic Memory Law for Dynamical Systems* (2026).

Lean is a proof assistant. The proofs here start from the population definitions in the 7 December manuscript, written out in [Model.lean](PredictiveMemory/Model.lean).

## What is proved

The theorem names, numbering and appendix references throughout this
guide refer to the 7 December population manuscript. The revised
Theorems A and B have written proofs for the broader output class.
Their sharpness proofs use explicit populations. The formal development
also retains the earlier fixed-dimensional upper bounds and the two-state
separation. Formalizing the two broader laws remains open.

| In the paper | Lean theorem | File |
| --- | --- | --- |
| Theorem A (Unrestricted memory law), all four bounds | `theoremA_proved : TheoremA` | [TheoremA.lean](PredictiveMemory/TheoremA.lean) |
| Theorem B (Cubic memory law), uniform upper bound for n ≥ 1 and sharp exponent for n ≥ 8 | `theoremB_proved : TheoremB` | [TheoremB.lean](PredictiveMemory/TheoremB.lean) |
| Proposition 1.1 (Two-state separation) | `twoState_every_fixed_c : TwoStateClause` | [Separation.lean](PredictiveMemory/Separation.lean) |
| The fixed fractions of the peak output, 1/2048 at a handoff and 1/32 for a simulator (Section 1 after Proposition 1.1, and "A fixed fraction of the output" in Section 3) | `twoState_fixedRatio : FixedRatioClause` | [Separation.lean](PredictiveMemory/Separation.lean) |
| Proposition 2.1 | `orders_bounded_by_population`, `staticFeasible_zero_iff_constant` | [FiniteOrders.lean](PredictiveMemory/FiniteOrders.lean), [Consequences.lean](PredictiveMemory/Consequences.lean) |

All names are in the namespace `PredictiveMemory`. The statements `TheoremA`, `TheoremB`, `TwoStateClause` and `FixedRatioClause` are defined in [Statements.lean](PredictiveMemory/Statements.lean).

## What is not proved

- **The bound (3.6)**, Q₂(ε) ≥ c√L, and the estimate B ≤ exp(C_H m) in Lemma 3.1 on which it rests. `exists_delay_kernel` proves that kernels with an arbitrarily small first moment about H exist. That is the part of Lemma 3.1 which Proposition 1.1 uses. `conditionalSup_eventually_ge_nat` proves a weaker fact than (3.6): for each n ≥ 2, Qₙ(ε) exceeds every fixed number as ε → 0.
- **Proposition A.1** on linear systems.
- **The proofs in the appendices as they are written.** Lean proves the statements above, in places by a different route. See "How the proof goes" and "Theorem B" below.

## Reading the statements

Lean checks the proofs. What a reader has to check is that the statements say what the paper says. They take about 260 lines: [Model.lean](PredictiveMemory/Model.lean) defines the class and the two orders, and [Statements.lean](PredictiveMemory/Statements.lean) states the theorems. The Lean names follow an earlier draft of the paper. This table translates them.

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
| Qₙ(ε), restricting the supremum to s_{ε/64}(P) ≤ 1 | `conditionalSup n ε` |
| peak output | `IsPeak P ρ` |

Four choices in `Model.lean` are worth knowing before comparing it with Section 2.

1. **Fields are total functions.** A unit's fields and readout are functions on all of ℝⁿ. Only their values on the cube matter. There they must agree with a function that is holomorphic on the complex neighbourhood of radius 1/4 and bounded by 20 (`HasNormalizedExtension`), and a solution that starts in the cube never leaves it (`invariant`).
2. **Solutions are data.** A unit carries a solution of the integral equation from every point of the cube under every input (`trajectory`, `solves`), where the paper derives its existence. Invariance and contraction are required of every solution, so the one supplied is the only one.
3. **The decoder does not see the handoff time.** The encoder is a family `E T`, continuous in `pastDist` for each `T` separately. The decoder `D q v t` receives the list, the future and the elapsed time. For each future and elapsed time it must be continuous in `q` on `attainable E`, the set of all lists that occur over all handoff times and pasts.
4. **Orders may be infinite.** `staticOrder` and `onlineOrder` take values in ℕ ∪ {∞}, with ∞ when no list length works. `TheoremA` asserts, through `LogBetween`, that both worst-case orders are finite. `TheoremB` asserts the same of Qₙ(ε).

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

**Theorem A, upper bounds (Appendices C and D).** Over a short block of time the flow of every unit is expanded in iterated integrals of the input, for every measurable input. The simulator's list holds a matrix for each block. Its entries depend only on the input, and each unit enters only through its own coefficients in the readout. Three banks of such matrices record staggered windows, with one shared clock, continuous gates and a continuous readout. The estimates cover partial blocks, repeated resets and the first window from rest. According to the review in [AUDIT.md](AUDIT.md), the Lean proof counts the entries of this matrix less economically than the paper does in Appendix C and obtains the same exponent n/(2n+1). [Expansion](PredictiveMemory/UpperFliess.lean) · [Count](PredictiveMemory/UpperJetCount.lean) · [Block scheme](PredictiveMemory/UpperScheme.lean) · [Simulator](PredictiveMemory/UpperOnline.lean) · [Rate](PredictiveMemory/UpperRate.lean)

**Theorem A, lower bounds (Appendices E and F).** As in the paper, the population has one unit for every assignment of d signs, all of the same weight. A fixed pulse schedule with variable amplitudes writes the joint state, and short pulse programs read it. The last step differs from the paper's. The paper moves the amplitudes along a sphere and bounds the gap between the two outputs by Taylor's theorem. The Lean proof uses a quantitative inverse function theorem. It finds pasts, continuous in the target, that bring the joint state exactly to every point of a small ball at one handoff time (`LowerFamily.WritableBall`). It then applies the Borsuk–Ulam theorem on a sphere in that ball and reads the two opposite states with one common future (`LowerFamily.sphere_of_ball`, `ObservableSphere.order_lower`). Taking the mean of the outputs contributes the factor 1/N. [Population](PredictiveMemory/LowerFamilyPopulation.lean) · [Pulse recovery](PredictiveMemory/LowerFamilyProbes.lean) · [Readout](PredictiveMemory/LowerPhysicalProbes.lean) · [Writer](PredictiveMemory/LowerPhysicalWrite.lean) · [Reaching the ball](PredictiveMemory/LowerWritable.lean) · [Sphere and output gap](PredictiveMemory/LowerFamilySphere.lean) · [Dimension bound](PredictiveMemory/ObservableSphere.lean) · [Assembly](PredictiveMemory/LowerFinalAssembly.lean)

**Two-state separation (Section 3).** The bilinear population, its exact response, the handoff error γ(H+μ) and the peak γ are in [Population.lean](PredictiveMemory/Population.lean), [Handoff.lean](PredictiveMemory/Handoff.lean) and [Peak.lean](PredictiveMemory/Peak.lean). For a simulator with fewer than d numbers, `collision_for_kernel` produces two inputs from rest, with a common read in each round, that lead to equal final simulator states and to outputs that differ by more than γ/8 at time one. The simulator may be unstable, and no bound on its field enters. The kernel is obtained differently from Appendix B. Finite sums of exponentials are dense in a real L² space, by a uniqueness property of Laplace transforms. Squaring such a sum and normalizing it gives a nonnegative kernel of integral one with a small first moment about H (`exists_delay_kernel` in [Kernel.lean](PredictiveMemory/Kernel.lean)). This argument gives no bound on the coefficients, which is why (3.6) is not proved here.

## Theorem B

For each fixed n ≥ 1 and each real η > 0 there is a threshold δ(n,η) > 0 such that for every 0 < ε < δ the supremum Qₙ(ε) is a finite natural k with k ≤ L^(3+η). For n ≥ 8 the threshold can be chosen so that the same k also satisfies L^(3−η) ≤ k. Here L = log(1/ε), the population has one input, and a population that needs no number at a handoff is included. In Lean it reads as follows. [Statements](PredictiveMemory/Statements.lean)

```lean
def conditionalSup (n : ℕ) (ε : ℝ) : ENat :=
  sSup {r | ∃ P : Ensemble n 1, staticOrder P (ε / 64) ≤ 1 ∧ onlineOrder P ε = r}

def CubicUpper : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ k : ℕ, conditionalSup n ε = (k : ENat) ∧
        (k : ℝ) ≤ digits ε ^ ((3 : ℝ) + η)

def CubicSharp : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ k : ℕ, conditionalSup n ε = (k : ENat) ∧
        digits ε ^ ((3 : ℝ) - η) ≤ (k : ℝ) ∧
        (k : ℝ) ≤ digits ε ^ ((3 : ℝ) + η)

def TheoremB : Prop := CubicUpper ∧ CubicSharp
```

The population, encoder, decoder, simulator and their continuity requirements use the same definitions as Theorem A. The supremum is taken in ℕ ∪ {∞}. Both numerical inequalities use an explicit equality Qₙ(ε) = ↑k for a natural k. The uniform upper-bound argument puts every member below the same natural floor before bounding the supremum. [Supremum bounds](PredictiveMemory/CubicBounds.lean) · [Independent statement review](AUDIT.md#independent-statement-review-of-theorem-b)

| Paper | Lean proof |
| --- | --- |
| One-number handoff, Appendices G–H | A chord of genuine pasts, a finite set of observation tests, and a positive moment decoder implement the one-number handoff. The accuracy and dimension bounds hold uniformly over populations. [Representative library](PredictiveMemory/BUpperLibrary.lean) · [Moment decoder](PredictiveMemory/BUpperChordDecoder.lean) |
| Input-driven simulator, Appendix H | Three staggered banks record the arriving input. The register count is 1 + 6B²·4^q + 6BD·4^q + 12BD, including the clock, prestart samples and both signs of each group transfer. With fixed degree q, the number D of retained moments is O(L) and B ≥ L. Positive mixtures propagate each correction. The uniform cell and restart estimates yield a continuous error bound for all times. [Register count](PredictiveMemory/BUpperRegisterLayout.lean) · [Bank error](PredictiveMemory/BUpperScheduleAccuracy.lean) · [Predictor and feedback](PredictiveMemory/BUpperRealPredictor.lean) |
| Lower experiment and return detection, Appendix I | The same packed design supplies the one-number handoff at every handoff time and, for each simulator whose list is too short, two genuine pasts. Their continuation is common, and the outputs of the population differ by more than 2ε at one observation time. [Handoff](PredictiveMemory/CubicAllCuts.lean) · [Signed gain](PredictiveMemory/BExperimentBankMeasured.lean) · [Return test](PredictiveMemory/BPhysicalReturnTables.lean) · [Physical gap](PredictiveMemory/CubicPhysicalExperiment.lean) |
| Eight-state population and sharpness, Appendix I | For every fixed error power B > 0, the index-N population has a divisor V ≥ 1 with log V ≤ C N log N. At every measurable input and time, its output multiplied by V differs from the ideal output of Appendix I, which Lean calls the score, by at most N^(−B). Readout scaling reaches every sufficiently small ε. Independent decaying states extend the result to each fixed n ≥ 8. [Eight-state theorem and lower bound](PredictiveMemory/CubicPackedLower.lean) · [Scaling and padding](PredictiveMemory/CubicIndex.lean) |

The Lean proof departs from the appendices in these places. The upper construction tracks each group's two signed moment vectors directly in their permanent registers. It initializes the first cell from rest and samples all later entries on a narrow interval immediately before the cell. The lower construction uses localized Taylor polynomials for the spatial phases and truncates the inner Gevrey sources before sampling the joint return table. The independent reviews give the bounds that pay for these choices. [Upper review](AUDIT.md#independent-review-of-the-conditional-upper-bound) · [Physical review](AUDIT.md#independent-eight-state-review-and-proof-differences)

Importing `PredictiveMemory` exposes `PredictiveMemory.theoremB_proved : PredictiveMemory.TheoremB`. The declaration combines `cubicUpper_proved` and `CubicExperiment.Packing.cubicLower_proved`. [Project root](PredictiveMemory.lean) · [Final theorem](PredictiveMemory/TheoremB.lean)

## Checking the proof

You need [elan](https://github.com/leanprover/elan), which installs the Lean version named in `lean-toolchain` (4.28.0). From this folder run

```sh
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

The first command downloads Mathlib's compiled files for the pinned commit. The second compiles the three Borsuk–Ulam modules and the 498 modules of this project from source, which took about ten minutes on a laptop with 12 cores. The third prints, for each main theorem, the axioms its proof depends on. The output should equal [AXIOMS.txt](AXIOMS.txt). Every theorem listed there depends only on `propext`, `Classical.choice` and `Quot.sound`, the three axioms of Lean's classical logic. A proof with a gap would show `sorryAx` in this list.

For a second check of the compiled proofs, run

```sh
LEAN_NUM_THREADS=2 lake env leanchecker PredictiveMemory
LEAN_NUM_THREADS=2 lake env leanchecker BasicResults
```

The first passes every declaration of the project to Lean's kernel again, and the second does the same for the three Borsuk–Ulam modules. Each prints nothing when all declarations are accepted, and nothing while it runs. The first took 27 minutes on a laptop with 12 cores and 16 GB of memory. Keep the limit of two workers: with the default number, the check used more memory than that machine has (see [AUDIT.md](AUDIT.md#verification-of-the-partial-formalization)).

Do not run `lake update`. It would replace the pinned versions of the libraries.

## What the proof depends on

- **Lean 4**, version 4.28.0. L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, Automated Deduction – CADE 28, Springer, 2021, pp. 625–635.
- **Mathlib**, at commit `8f9d9cf`. The mathlib Community, *The Lean mathematical library*, Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), pp. 367–381.
- **The Borsuk–Ulam theorem**, which is not in Mathlib. It comes from Mario Ullrich's library [Lean-ContMeasurements](https://github.com/mario-ullrich/Lean-ContMeasurements) at commit `afa4974`, released under the Apache 2.0 license. This project compiles three of its files unmodified: `GridSimplex.lean`, `Tucker.lean` and `BorsukUlam.lean` in `BasicResults/`. They prove the theorem from Tucker's lemma. The form used here, in [ReplayTopology.lean](PredictiveMemory/ReplayTopology.lean), says that a continuous odd map from the unit sphere of ℝᵐ to ℝᵏ with k < m has a zero.

`lakefile.toml` and `lake-manifest.json` give the full commit of each library, including those that Mathlib itself needs.

## How this was written and checked

The initial Lean formalization was written with OpenAI Codex on 4 December 2026. A separate Codex review, which had not written the definitions, translated `Model.lean` and `Statements.lean` back into mathematics and compared them clause by clause with the paper. Its record is [AUDIT.md](AUDIT.md).

On 5 December 2026 the checks above were repeated independently with Anthropic Claude. Everything outside Mathlib was recompiled from source: the 160 modules of this project and the three Borsuk–Ulam modules. The axiom report was identical to `AXIOMS.txt`, and `leanchecker` accepted all 163 modules. The sources contain no `sorry`, no added axiom and no `native_decide`. Claude also compared `Model.lean` and `Statements.lean` with Sections 1 and 2 of the paper and found that they agree.

On 6 December 2026 three definitions were removed from `Statements.lean`: `conditionalSup`, `CubicClause` and `TheoremB`. They stated an earlier form of Theorem B without proof, and nothing used them. One comment was corrected. The project was then rebuilt with the official Lean 4.28.0 release, checked against its published SHA-256, and the axiom report was again identical to `AXIOMS.txt`. The `leanchecker` run was not repeated after this change.

On 7 December 2026, Codex agents formalized the current Theorem B statement and partial results, reviewed the statement independently, and checked the physical law and score against the manuscript. A clean `lake build` compiled 200 project modules and the three Borsuk–Ulam modules from source using the installed pinned Mathlib artifacts. `lake env lean AxiomAudit.lean` returned the three allowed axioms for each of 43 declarations. Its output matched `AXIOMS.txt`. With `LEAN_NUM_THREADS=2`, both `lake env leanchecker` and `lake env leanchecker BasicResults` exited successfully without output. At the time of that run, the assembly required two explicit hypotheses. The completed construction supplies both the uniform recorder and the physical family. [Verification record](AUDIT.md#verification-of-the-partial-formalization)

The final 7 December build includes `PredictiveMemory.theoremB_proved : PredictiveMemory.TheoremB`. A clean `lake build` compiled all 498 project modules and the three imported Borsuk–Ulam modules. In that copy, `lake env lean AxiomAudit.lean` reproduced the working-tree output for 58 declarations, including the unconditional theorem. With `LEAN_NUM_THREADS=2`, both `lake env leanchecker` and `lake env leanchecker BasicResults` exited with status 0 and empty output. The final theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. [Full verification](AUDIT.md#verification-of-the-full-theorem) · [Axiom output](AXIOMS.txt)

On 7 December 2026 the final build was also checked independently with Anthropic Claude, in a separate copy that shared only the installed libraries. All 498 modules were recompiled from source, the axiom report was identical to `AXIOMS.txt`, and `leanchecker` accepted all 498 modules and the three Borsuk–Ulam modules. As a control, a false theorem added with Lean's kernel check switched off compiled and reported no axioms, and `leanchecker` rejected it. The sources contain no `sorry`, no added axiom, no `native_decide` and no metaprogramming apart from two local tactic macros. The statement `TheoremB` depends only on `Model.lean`, `Statements.lean` and Mathlib, and `Model.lean` is unchanged from the version published here on 6 December. Claude compared the statement with Theorem B and Section 2 of the paper and found that they agree. It also wrote the two sentences of Theorem B in Lean directly from the paper and derived both from `theoremB_proved`. [Record](AUDIT.md#independent-check-with-anthropic-claude)

The proofs, about 52,400 lines in 498 modules, are checked by Lean's kernel. They have not been reviewed line by line. The README of the Borsuk–Ulam library says that its Lean proofs were produced with AI assistance. The same kernel and axiom checks cover them.

## Files

The Lean modules are in `PredictiveMemory/`.

- `Model.lean` and `Statements.lean` hold the definitions and the statements.
- The 30 files `Upper*.lean` prove the upper bounds of Theorem A.
- The 93 files `Lower*.lean`, with `AdaptiveGram.lean`, `InputChannels.lean` and `ObservableSphere.lean`, prove the lower bounds of Theorem A.
- `TheoremAAssembly.lean`, `TheoremAProgress.lean` and `TheoremA.lean` combine them.
- The `BUpper*`, `BExperiment*`, `BPhysical*` and `Cubic*` modules, together with `ReadoutScaling.lean`, `StatePadding.lean` and `TheoremBProgress.lean`, prove the uniform recorder estimate and the physical lower bound. `TheoremB.lean` combines them.
- The remaining files hold general facts about solutions under measurable inputs, Proposition 2.1 and the two-state separation of Section 3, which ends in `Separation.lean`.

At the top level, `AxiomAudit.lean` asks Lean for the axioms behind each main theorem and `AXIOMS.txt` is its expected output.
