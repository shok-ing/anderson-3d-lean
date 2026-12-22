# Quantum diffusion at fixed weak disorder on Z^3 with random signs: a Lean 4 proof

By Silas Hokanson, with GPT 6.3 Astra, Gemini Neon and Claude. See [Use of AI](#use-of-ai).

The paper with the written proof is in [`paper/`](paper/): [PDF](paper/main.pdf).

## The theorems

On ℓ²(ℤ³) let

(H_σ f)(x) = −Σ_{|h|₁ = 1} f(x + h) + σ X_x f(x),

where the X_x are independent and equal to 1 or −1 with probability 1/2 each. The spectrum of H_0 is [−6, 6].

A *packet* with energies in an open interval I is a random vector ψ in ℓ²(ℤ³) that depends measurably on the signs and lies almost surely in the range of the spectral projection 1_I(H_σ). Let μ_ψ be its spectral measure. For D > 0 let

g_D(y) = (4πD)^(−3/2) exp(−|y|² / (4D)), y ∈ ℝ³,

be the heat kernel with diffusion constant D at time one.

**Theorem 1.** For every compact interval [a, b] ⊂ (−6, 6) there are an open interval I = (u, v) with [a, b] ⊂ I and −6 < u < v < 6, and a number σ₀ > 0, such that for each fixed σ with 0 < σ < σ₀ there is a deterministic measurable function D > 0 with the following property. For every packet ψ with energies in I and every bounded continuous function Φ on ℝ³,

Σ_x |(e^{−iTH_σ} ψ)(x)|² Φ(x/√T) → ∫ ∫ Φ(y) g_{D(E)}(y) dy dμ_ψ(E) in probability as T → ∞.

The disorder σ is fixed while T → ∞. So the part of the packet at energy E spreads like a heat kernel with diffusion constant D(E).

**Theorem 2.** In Theorem 1 the interval, σ₀ and D can be chosen so that also, for each σ, D is bounded, and the following holds. Let X_T = Σ_x |x|² |(e^{−iTH_σ} ψ)(x)|², which may be infinite.

1. For every packet ψ with energies in I and every δ > 0, the probability of X_T/T < 6 ∫ D dμ_ψ − δ tends to zero as T → ∞. The number 6 ∫ D dμ_ψ is finite, and it is positive where ψ ≠ 0.
2. Every nonempty open subinterval of I has a packet that has norm one almost surely and for which X_T is finite in every sample and at every time.

So the second moment grows at least linearly, in probability.

In Lean, `Anderson3D/PrefixStageDiffusion.lean` and `Anderson3D/PrefixStageMain.lean`:

```lean
/-- Heat kernel of `∂ₜ = D Δ` on `ℝ³` at time one. -/
def heat (D : ℝ) (y : R3) : ℝ := (4 * Real.pi * D) ^ (-(3 / 2) : ℝ) * Real.exp (-(∑ i, y i ^ 2) / (4 * D))

/-- Every packet with energies in `(u, v)` spreads on the scale `√T` as the mixture of heat kernels `heat (D E)` over its
own spectral measure, in probability with respect to the signs. -/
def DiffusesOn (σ u v : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ ψ : Config3D → Hilb3D, AEStronglyMeasurable ψ bernoulliMeasure3D →
    (∀ᵐ ω ∂bernoulliMeasure3D, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)))) →
    ∀ Φ : R3 → ℝ, Continuous Φ → (∃ B, ∀ y, |Φ y| ≤ B) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T : ℝ => bernoulliMeasure3D {ω | ε ≤ |(∑' x : Site3D, ‖evol σ ω T (ψ ω) x‖ ^ 2 * Φ (spos T x)) -
        ∫ E, (∫ y : R3, Φ y * heat (D E) y) ∂(vectorMeasure σ ω (ψ ω))|}) atTop (𝓝 0)

/-- **The final theorem.** For every compact `[a, b] ⊂ (-6, 6)` and every small fixed disorder there is a deterministic
measurable positive diffusion constant on a larger open window. -/
def DiffusionTheorem : Prop :=
  ∀ a b : ℝ, -6 < a → a ≤ b → b < 6 → ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∃ D : ℝ → ℝ, Measurable D ∧ (∀ E, 0 < D E) ∧ DiffusesOn σ u v D

/-- **The final theorem.** For every compact interval in `(-6, 6)` and every small fixed disorder, wave packets with energies near it diffuse, in probability. -/
theorem diffusion_main : DiffusionTheorem := diffusion_of_runs goodRuns
```

`Anderson3D/DiffuFinalLow.lean` and `Anderson3D/DiffuFinalFin.lean`:

```lean
/-- `∑ₓ |x|² |(e^{-iTH} ψ)(x)|²` as a sum in `[0, ∞]`. -/
def sqDisp (σ : ℝ) (ω : Config3D) (ψ : Hilb3D) (T : ℝ) : ℝ≥0∞ :=
  ∑' x : Site3D, ENNReal.ofReal (‖evol σ ω T ψ x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2)

/-- **At least linear growth** for every packet with energies in `(u, v)`: the slope `6 ∫ D dμ_ψ` is finite, it is positive
where the packet is not zero, and `X_T / T` is not below it by `δ`, up to a probability that tends to zero. -/
def GrowsLinearly (σ u v : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ ψ : Config3D → Hilb3D, AEStronglyMeasurable ψ bernoulliMeasure3D →
    (∀ᵐ ω ∂bernoulliMeasure3D, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v)))) →
    (∀ ω, Integrable D (vectorMeasure σ ω (ψ ω)) ∧ (ψ ω ≠ 0 → 0 < 6 * ∫ E, D E ∂(vectorMeasure σ ω (ψ ω)))) ∧
    ∀ δ : ℝ, 0 < δ → Tendsto (fun T : ℝ => bernoulliMeasure3D {ω | sqDisp σ ω (ψ ω) T / ENNReal.ofReal T <
      ENNReal.ofReal (6 * (∫ E, D E ∂(vectorMeasure σ ω (ψ ω))) - δ)}) atTop (𝓝 0)

/-- The lower bound for finite numbers: in every open subinterval of `(u, v)` a measurable packet, of norm one in almost every
sample, whose second moment is a convergent real sum in every sample and at every time. -/
def FiniteExamples (σ u v : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ c d : ℝ, u ≤ c → c < d → d ≤ v → ∃ ψ : Config3D → Hilb3D, Measurable ψ ∧
    (∀ ω, ψ ω ∈ range (spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)))) ∧ (∀ ω, ‖ψ ω‖ ≤ 1) ∧
    (∀ᵐ ω ∂bernoulliMeasure3D, ‖ψ ω‖ = 1) ∧
    (∀ ω, ∀ T : ℝ, Summable fun x : Site3D => ‖evol σ ω T (ψ ω) x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2) ∧
    (∀ᵐ ω ∂bernoulliMeasure3D, 0 < 6 * ∫ E, D E ∂(vectorMeasure σ ω (ψ ω))) ∧
    ∀ δ : ℝ, 0 < δ → Tendsto (fun T : ℝ => bernoulliMeasure3D {ω |
      (∑' x : Site3D, ‖evol σ ω T (ψ ω) x‖ ^ 2 * ∑ i, (x i : ℝ) ^ 2) / T <
        6 * (∫ E, D E ∂(vectorMeasure σ ω (ψ ω))) - δ}) atTop (𝓝 0)

/-- The final theorem, at least linear growth for every packet, and packets for which it compares finite numbers, all for the
same window, disorder and `D`. -/
def DiffusionFinite : Prop :=
  ∀ a b : ℝ, -6 < a → a ≤ b → b < 6 → ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∃ (D : ℝ → ℝ) (K : ℝ), Measurable D ∧ (∀ E, 0 < D E ∧ D E ≤ K) ∧ DiffusesOn σ u v D ∧ GrowsLinearly σ u v D ∧
        FiniteExamples σ u v D

/-- **At least linear growth, for finite numbers**, together with the final theorem, without hypotheses. The matching upper
bound is not claimed. -/
theorem diffusion_finite : DiffusionFinite := by
```

Both theorems are in the namespace `DiffuSketch` and have no hypotheses. `evol σ ω T` is e^{−iTH_σ}, `spos T x` is x/√T, `vectorMeasure σ ω ψ` is μ_ψ, and `bernoulliMeasure3D` is the law of the signs. The definitions are in `Defs.lean`, `OperatorSpectral.lean`, `VectorMeasure.lean`, `SpectralProjection.lean`, `DiffuOp.lean`, `DiffuLevy.lean` and `DiffuPacket.lean`.

`Anderson3D/DiffuFinalCor.lean` has three further results: convergence in L¹ if the mean of ‖ψ‖² is finite (`DiffusesOn.l1`), packets of norm one (`diffusion_withPackets`), and uniqueness of D up to null sets of the averaged spectral measure (`coef_unique`).

The same code proves that the spectrum in I is purely absolutely continuous (`Anderson3D.anderson_main` in `MainTheorem.lean`). Nothing about the spectrum is assumed.

## What is not claimed

- No limit of X_T/T, and no upper bound of order T for X_T. Theorem 2 gives a lower bound only. (`msd_limit` in `MsdLimit.lean` has a bound for the fourth moment as a hypothesis, which is not proved here.)
- No formula for D, no explicit bounds, no continuity in E and no behavior as σ → 0. D matters only up to null sets of the averaged spectral measure, so "D(E) > 0 for every E" is a choice of a version.
- Convergence in probability, for one packet and one Φ at a time. No almost sure convergence, no single event for all packets, and no rate.
- Nothing about a start at a single site. The energies of such a state are not confined to I.
- No value for σ₀. It depends on [a, b], and the proof gives only that it exists.
- Only fair signs in dimension three. Nothing at strong disorder or at the band edges ±6.
- No convergence of paths to Brownian motion.

## Use of AI

This work was produced by AI systems. The original proof was written mainly by GPT 6.3 Astra, with contributions by Gemini Neon. Claude wrote the text of the paper and the Lean proof for diffusion. The part of the Lean code that this folder shares with the proof of purely absolutely continuous spectrum was written by Gemini Neon and Claude.

Silas Hokanson directed the work through custom agentic tooling. The work has not undergone human review. Lean checks the proofs of the theorems as they are stated in Lean, but it does not check that these statements are equivalent to the results in the paper.

## Versions

- Lean `leanprover/lean4:v4.35.0-rc3` (`lean-toolchain`)
- Mathlib commit `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22` (`lakefile.lean`, `lake-manifest.json`)

## Build

With `elan` installed, in this folder:

```
lake exe cache get
lake build
```

There are 920 modules in `Anderson3D/` and 5 in `AndersonTools/`. The build shows one warning, about a Mathlib import that has a new name (`MsdLogDet.lean`).

**Do not mix this folder with the code of the companion theorem** (purely absolutely continuous spectrum). 561 files have the same name in both, but 52 of them have different contents (not counting line ends). Each folder is complete and is built on its own.

## Check

**The axioms.** `Restate.lean` (below) prints the axioms of the restated theorem. For the two theorems themselves, put these lines into a new file `Axioms.lean` in this folder and run `lake env lean Axioms.lean` after the build:

```lean
import Anderson3D.DiffuFinalFin
#print axioms DiffuSketch.diffusion_main
#print axioms DiffuSketch.diffusion_finite
```

Expected for each: `[propext, Classical.choice, Quot.sound]`.

**The statement.** `Restate.lean` states Theorem 1 again with Mathlib definitions only (`Audit.restated`), so a reader can judge it without the definitions of this project. There e^{−iTH} is the exponential series, and μ_ψ is fixed by its moments. It is proved from `diffusion_main`. `Audit.restated_witness` shows that packets of norm one exist, so the statement is not vacuous. The file is not part of the proof, no module imports it, and `lake build` does not build it. It was written by an AI system. After the build:

```
lake env lean Restate.lean
```

**The compiled modules**, a second time with Lean's kernel (Unix shell). This covers the modules here and does not replay Mathlib:

```
find Anderson3D AndersonTools -name '*.lean' | sed 's/\.lean$//; s,/,.,g' | xargs -n 1 -P 4 lake env leanchecker
```

**The files:** `sha256sum -c SHA256SUMS.txt`.

## License and citation

The code is under the MIT license (`LICENSE`): free use, with the copyright notice kept. The paper in `paper/` is under CC BY 4.0. If you use it, please cite the paper as described in `CITATION.cff`.

Mathlib is only a dependency. It is not included here and keeps its own license (Apache 2.0).

## Names and comments

In comments, "the diffusion paper" is the paper named in `CITATION.cff`, and "the spectral paper" is the companion paper *Purely absolutely continuous spectrum for weak Bernoulli disorder in three dimensions*. Section and statement numbers refer to the preprints of 2026.

The namespace `DiffuSketch` of the final theorems is an old name. It contains complete proofs.

Many file names begin with a short name for a part of the proof:

- `GapA…` (Part A in comments): the random trials on the tiles, the sweep over all tiles and the resets.
- `GapB…` (Part B): the clearing of pending sites, called "heat" in the code.
- `GapC…` (Part C): the simultaneous commit and the geometry of the pending sites.
- `Aug…`, `Bdry…`, `VarStep…`: the construction for diffusion, with an improved estimate for the sweep and a sequence of finite volumes.
- `Prefix…`: the limit law of the first stages of this construction.
- `Diffu…`: from the finite volumes to the diffusion limit. `DiffuFinal…` and `MomTime…` are for Theorem 2.

The word "Gap" does not mark a missing step.

"Repaired" in names such as `MasterRepair3Final.lean` and `FullAssemblyRepaired3.lean` marks the version of the inputs that the final proof uses. The first version, `StageReplayInputs`, asks for too much, as `GapCObstruction.lean` shows. It is still in the code, because later files use parts of it. No main theorem has it as a hypothesis.

`AndersonTools/` contains general lemmas on martingales and traces, and the numerical constants of the proof. The ending `Par` marks these constants (parameters), such as `deltaPar`.
