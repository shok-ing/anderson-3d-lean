# Quantum diffusion at fixed weak disorder on Z^3 with random signs: a Lean 4 proof

By Silas Hokanson, with GPT 6.3 Astra, Gemini Neon and Claude. See [Use of AI](#use-of-ai).

The paper with the written proof is in [`paper/`](paper/): [PDF](paper/main.pdf). It is also on [Hexagon, 2612.05967](https://hexagonmath.org/2612.05967v1).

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

**Theorem 3.** For all −6 < u < v < 6 there is a number σ₀ > 0 such that for each fixed σ with 0 < σ < σ₀ there is a deterministic measurable function D with 0 < D ≤ K for some number K, for which all of the following holds on the interval I = (u, v) itself.

1. The limit law of Theorem 1 and the statements of Theorem 2.
2. *Exact growth for smooth packets.* Let ψ = Σ_j F_j(H_σ) w_j be a finite sum, where the F_j are smooth complex functions with compact support in I and the w_j are fixed vectors of finite support. Then X_T/T → 6 ∫ D dμ_ψ as T → ∞, in mean and in probability. More precisely, the matrix of the second moments Σ_x x_i x_k |(e^{−iTH_σ} ψ)(x)|², divided by T, converges to 2 (∫ D dμ_ψ) δ_ik in L^q of the signs for 1 ≤ q < 2.
3. *Conductivity.* The averaged spectral measure of δ₀ has a density ρ on I. Let V = i[H_σ, ℓ·x] be the velocity in a direction ℓ ∈ ℝ³, R = (H_σ − E − iη)⁻¹ and Im R = (R − R*)/(2i). For every compact set K' in I

   ∫_{K'} | π⁻¹ 𝔼⟨δ₀, V (Im R) V (Im R) δ₀⟩ − |ℓ|² ρ(E) D(E) | dE → 0 as η ↓ 0.

The packets of part 2 include F(H_σ)δ₀, which is not almost surely zero if F ≠ 0.

In the paper, Theorem 1 is Theorem 1.1, and Theorem 2 is Theorem 1.2 with Remark 1.3. Part 2 of Theorem 3 is contained in Theorem 1.5 (exact growth), and part 3 is Theorem 1.6 (conductivity). Theorem 1.5 also has a version for test functions of polynomial growth, and the mean slope for F(H_σ)δ₀. The Lean statement contains both. The paper states its theorems for some interval I around a given compact interval. Theorem 3 holds on every given interval (u, v), which is slightly stronger.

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

`Anderson3D/ExactDiffusion.lean` and `Anderson3D/ExactMeanSquare.lean`:

```lean
/-- **One window, one threshold, one `D`**: the averaged spectral measure has a density; `D` is measurable, positive and bounded; the
limit law for every packet; exact growth for smooth packets, and conductivity; the lower bound for every packet, with examples. -/
def ExactDiffusion : Prop :=
  ∀ u v : ℝ, -6 < u → u < v → v < 6 → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → dosW σ u v ≪ volume ∧
    ∃ (D : ℝ → ℝ) (K : ℝ), Measurable D ∧ (∀ E, 0 < D E ∧ D E ≤ K) ∧ DiffusesOn σ u v D ∧ GrowthAndConductivity σ u v D ∧
      GrowsLinearly σ u v D ∧ FiniteExamples σ u v D

theorem exact_diffusion : ExactDiffusion := by

/-- **The mean square displacement over `T` converges to `6 ∫ D dμ_ψ`**, in mean and in probability. All functions are measurable. -/
theorem mean_square_limit {K : ℝ} (h : LinearGrowth σ u v D) (hK : ∀ E, 0 < D E ∧ D E ≤ K) {n : ℕ} {F : Fin n → ℝ → ℂ} {w : Fin n → Hilb3D}
    (hF : ∀ j, SmoothFilter u v (F j)) (hw : ∀ j, w j ∈ FinSupp) :
    Tendsto (fun T : ℝ => ∫⁻ ω, ‖T⁻¹ * meanSquare σ ω (pkt σ F w ω) T - 6 * ∫ E, D E ∂(vectorMeasure σ ω (pkt σ F w ω))‖ₑ
      ∂bernoulliMeasure3D) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℝ => bernoulliMeasure3D {ω |
      ε ≤ |T⁻¹ * meanSquare σ ω (pkt σ F w ω) T - 6 * ∫ E, D E ∂(vectorMeasure σ ω (pkt σ F w ω))|}) atTop (𝓝 0)
```

`GrowthAndConductivity` is in `MsdMainCond.lean`, `LinearGrowth` in `MsdFinal.lean`, the packet `pkt` in `MsdFinalPkt.lean`, `kubo` in `MsdFinalCond.lean`. `ExactDiffusion.lean` also shows that `ExactDiffusion` contains `DiffusionFinite` (`finite_of_exact`). `ExactCoef.lean` shows that any D with exact growth agrees with any D of the limit law on the same interval, up to null sets of the averaged spectral measure (`coef_same`).

Theorems 1 and 2 are in the namespace `DiffuSketch` and Theorem 3 in `Anderson3D.Exact`. They have no hypotheses, and the hypothesis `h` of `mean_square_limit` is part of `ExactDiffusion`. `evol σ ω T` is e^{−iTH_σ}, `spos T x` is x/√T, `vectorMeasure σ ω ψ` is μ_ψ, and `bernoulliMeasure3D` is the law of the signs. The definitions are in `Defs.lean`, `OperatorSpectral.lean`, `VectorMeasure.lean`, `SpectralProjection.lean`, `DiffuOp.lean`, `DiffuLevy.lean` and `DiffuPacket.lean`.

`Anderson3D/DiffuFinalCor.lean` has three further results: convergence in L¹ if the mean of ‖ψ‖² is finite (`DiffusesOn.l1`), packets of norm one (`diffusion_withPackets`), and uniqueness of D up to null sets of the averaged spectral measure (`coef_unique`).

The same code proves that the spectrum in I is purely absolutely continuous (`Anderson3D.anderson_main` in `MainTheorem.lean`). Nothing about the spectrum is assumed.

## What is not claimed

- Exact growth is proved for the smooth packets of Theorem 3 only. For a general packet with energies in I there is no limit of X_T/T and no upper bound of order T. Theorem 2 gives a lower bound, and X_T may be infinite. Sharp spectral cut-offs, and vectors w_j or coefficients that depend on the signs, are not among the smooth packets.
- Exact growth holds in mean and in probability. Nothing is claimed almost surely for all large T.
- The conductivity is the average over the signs of the formula in Theorem 3, and its limit is in L¹ of the energy. Nothing is claimed at a single given energy, for a single sample, or for a positive temperature or frequency. ρD is not claimed to be positive at almost every energy.
- No formula for D, no explicit bounds, no continuity in E and no behavior as σ → 0. D matters only up to null sets of the averaged spectral measure, so "D(E) > 0 for every E" is a choice of a version.
- The limit law holds in probability, for one packet and one Φ at a time. No almost sure convergence, no single event for all packets, and no rate.
- Nothing about a start at a single site. The energies of such a state are not confined to I.
- No value for σ₀. It depends on the interval, and the proof gives only that it exists.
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

There are 1057 modules in `Anderson3D/` and 5 in `AndersonTools/`. The build shows one warning, about a Mathlib import that has a new name (`MsdLogDet.lean`).

On 22 December 2026 the project was built from a folder without compiled files of its own modules, with a compiled copy of Mathlib. There were no errors, and all 1062 modules were compiled. This took 19 minutes on a server with many cores, and it takes longer on a small computer. The checks below of the axioms, the statement and the compiled modules were passed on the same day.

**Do not mix this folder with the code of the companion theorem** (purely absolutely continuous spectrum). 561 files have the same name in both, but 52 of them have different contents (not counting line ends). Each folder is complete and is built on its own.

## Check

**The axioms.** `Restate.lean` (below) prints the axioms of the restated theorems. For the theorems themselves, put these lines into a new file `Axioms.lean` in this folder and run `lake env lean Axioms.lean` after the build:

```lean
import Anderson3D.ExactMeanSquare
import Anderson3D.ExactCoef
#print axioms DiffuSketch.diffusion_main
#print axioms DiffuSketch.diffusion_finite
#print axioms Anderson3D.Exact.exact_diffusion
#print axioms Anderson3D.Exact.mean_square_limit
#print axioms Anderson3D.Exact.coef_same
```

Expected for each: `[propext, Classical.choice, Quot.sound]`.

**The statement.** `Restate.lean` states Theorem 1 (`Audit.restated`) and Theorem 3 without the statements of Theorem 2 (`Audit.restated_exact`) again with Mathlib definitions only, so a reader can judge them without the definitions of this project. There e^{−iTH} is the exponential series, μ_ψ is fixed by its moments, F(H) is Mathlib's functional calculus, and the resolvent is the inverse of H − z. They are proved from `diffusion_main` and `exact_diffusion`. `Audit.restated_witness` shows that packets of norm one exist, and `Audit.restated_exact_witness` that F(H)δ₀ is not almost surely zero if F ≠ 0, so the statements are not vacuous. The file is not part of the proof, no module imports it, and `lake build` does not build it. It was written by an AI system. After the build:

```
lake env lean Restate.lean
```

**The compiled modules**, a second time with Lean's kernel (Unix shell). This covers the modules here and does not replay Mathlib:

```
find Anderson3D AndersonTools -name '*.lean' | sed 's/\.lean$//; s,/,.,g' | xargs -n 1 -P 4 lake env leanchecker
```

**The files:** `sha256sum -c SHA256SUMS.txt`.

## Changes since v1

- New: Theorem 3, with the theorems `exact_diffusion`, `mean_square_limit` and `coef_same`. 137 modules were added in `Anderson3D/`. The 925 modules of v1 are unchanged.
- `Restate.lean` also restates the limit law, exact growth and conductivity from `exact_diffusion`.
- The paper has the new Theorems 1.5 and 1.6, Sections 13 and 14, and Appendices B to G. Theorems 1.1 and 1.2 and the numbers in Sections 1 to 12 and Appendix A are unchanged. Proposition 10.1 has one more conclusion. The section on Lean is now Section 15 (before 13), and the one on the use of AI is now Section 16 (before 14).

## License and citation

The code is under the MIT license (`LICENSE`): free use, with the copyright notice kept. The paper in `paper/` is under CC BY 4.0. If you use it, please cite the paper as described in `CITATION.cff`.

Mathlib is only a dependency. It is not included here and keeps its own license (Apache 2.0).

## Names and comments

In comments, "the diffusion paper" is the paper named in `CITATION.cff`, and "the spectral paper" is the companion paper *Purely absolutely continuous spectrum for weak Bernoulli disorder in three dimensions*. Section and statement numbers refer to the preprints of 2026. The numbers of the diffusion paper that occur in comments are the same in both versions of the paper.

The namespace `DiffuSketch` of the final theorems is an old name. It contains complete proofs.

Many file names begin with a short name for a part of the proof:

- `GapA…` (Part A in comments): the random trials on the tiles, the sweep over all tiles and the resets.
- `GapB…` (Part B): the clearing of pending sites, called "heat" in the code.
- `GapC…` (Part C): the simultaneous commit and the geometry of the pending sites.
- `Aug…`, `Bdry…`, `VarStep…`: the construction for diffusion, with an improved estimate for the sweep and a sequence of finite volumes.
- `Prefix…`: the limit law of the first stages of this construction.
- `Diffu…`: from the finite volumes to the diffusion limit. `DiffuFinal…` is for Theorem 2.
- `Mom…` and `Msd…`: the moments of the position, for Theorem 3. Some of them are used for Theorem 2 as well.
- `Exact…`: Theorem 3.

The word "Gap" does not mark a missing step.

Comments in `Mom…` and `Msd…` cite the "moment proof" and its steps. This is the proof of the bound for the fourth moment, in Section 13 and Appendices B to G of the paper. The paper does not use the numbers of the steps. They correspond to it as follows. The formal proof differs from the text in some details, see Subsection 15.5 of the paper.

| Steps in comments | Content | In the paper |
|---|---|---|
| 1, 2 | the run from the first late stage on, the good event | Subsections 13.2, C.1, D.5 and E.4 |
| 3 | the weights | Subsection B.2 |
| 4 to 9 | the potential, and its change in one slot of a tile | Appendix B |
| 10 to 12 | localization, one tile, one sweep | Subsections C.2 to C.4 |
| 13, 14 | the end of a sweep, the resets | Subsection C.5 |
| 15 | *Proposition 5*, the bound for one group of stages (`GroupInput`) | Proposition C.1 |
| 16, 17 | the density of active sites, the chain bound | Lemma 13.5(v), Subsections D.1 to D.4 |
| 18 | the recursion, with the result *Theorem A* (`TheoremA`) | Subsection D.5, Theorem 13.1 |
| 21 to 27 | the mask, and from the active sites to all sites, with the result *Theorem B* (`ResolventFourth`) | Appendices E and F, Theorem 13.2 |
| 28 | times and the lattice, with the result *Theorem C* (`Moment4`) | Appendix G, Theorem 13.3 |

Subsection 15.4 of the paper has a table with the Lean names and modules of the single results.

A file whose name or comments say "conditional" or "hypothesis" proves a step from an input. `ExactGrowth.lean` and `ExactDiffusion.lean` supply all inputs.

`CorollaryLiZhang.lean` states a published theorem of Li and Zhang, which is not proved here. None of the theorems above uses it. Its file is in this folder because other files import it.

"Repaired" in names such as `MasterRepair3Final.lean` and `FullAssemblyRepaired3.lean` marks the version of the inputs that the final proof uses. The first version, `StageReplayInputs`, asks for too much, as `GapCObstruction.lean` shows. It is still in the code, because later files use parts of it. No main theorem has it as a hypothesis.

`AndersonTools/` contains general lemmas on martingales and traces, and the numerical constants of the proof. The ending `Par` marks these constants (parameters), such as `deltaPar`.
