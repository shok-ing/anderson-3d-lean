# Purely absolutely continuous spectrum for weak Bernoulli disorder on Z^3: a Lean 4 proof

By Silas Hokanson, with GPT 6.3 Astra, Gemini Neon and Claude. See [Use of AI](#use-of-ai).

## The theorem

On ℓ²(ℤ³) let

(H_σ f)(x) = −Σ_{|h|₁ = 1} f(x + h) + σ X_x f(x),

where the X_x are independent and equal to 1 or −1 with probability 1/2 each. The spectrum of H_0 is [−6, 6].

**Theorem.** For every compact interval [a, b] ⊂ (−6, 6) there are an open interval I = (u, v) with [a, b] ⊂ I and −6 < u < v < 6, and a number σ₀ > 0, such that for each fixed σ with 0 < σ < σ₀ the following holds almost surely:

1. I lies in the spectrum of H_σ.
2. The spectral projection 1_I(H_σ) maps ℓ²(ℤ³) into the absolutely continuous subspace of H_σ. So the spectrum in I is purely absolutely continuous.
3. Every nonempty open subinterval of I has a nonzero spectral projection.

In Lean, `Anderson3D/MainTheorem.lean`:

```lean
theorem anderson_main {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∀ᵐ ω ∂bernoulliMeasure3D,
        Ioo u v ⊆ spectrum ℝ (ham3D σ ω) ∧
        range (spectralProj σ ω (measurableSet_Ioo (a := u) (b := v))) ⊆ (acSubspace σ ω : Set Hilb3D) ∧
        ∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
          spectralProj σ ω (measurableSet_Ioo (a := c) (b := d)) ≠ 0 := by
```

The definitions it uses are in `Anderson3D/Defs.lean`, `OperatorSpectral.lean`, `VectorMeasure.lean` and `SpectralProjection.lean`.

The paper with the written proof is in [`paper/`](paper/): [PDF](paper/main.pdf). It is also on [Hexagon, 2612.05938](https://hexagonmath.org/2612.05938v1).

## What is not claimed

- No value for σ₀. It depends on [a, b], and the proof gives only that it exists.
- Nothing at strong disorder, at the band edges ±6 or outside the band.
- Nothing about localization, a mobility edge, transport or diffusion.
- No bound on the density of the spectral measures.
- No single event of probability one for all σ at once.

This is not the first public Lean 4 code for absolutely continuous spectrum in the three-dimensional Anderson model. There is also code for uniform disorder (https://github.com/cadamcat/anderson-ac-lean4) and for bounded densities of compact support (https://github.com/ad-he-nx/anderson-ac-lean). The law here has two atoms and no density.

## Use of AI

This work was produced by AI systems. The proof and the paper were written mainly by GPT 6.3 Astra, with contributions by Gemini Neon. The Lean proof was written by Gemini Neon and Claude. Claude also updated the discussion of related work and the bibliography in the paper.

Silas Hokanson directed the work through custom agentic tooling. The work has not undergone human review. Lean checks the proof of the theorem as it is stated in Lean, but it does not check that this statement is equivalent to the result in the paper.

## Versions

- Lean `leanprover/lean4:v4.35.0-rc3` (`lean-toolchain`)
- Mathlib commit `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22` (`lakefile.lean`, `lake-manifest.json`)

## Build

With `elan` installed, in this folder:

```
lake exe cache get
lake build
```

There are 558 modules in `Anderson3D/` and 5 in `AndersonTools/`. The build prints the axioms of the main theorem (module `Anderson3D.MainTheoremProbe`). Expected: `[propext, Classical.choice, Quot.sound]`.

## Check

**The statement.** `Restate.lean` states the theorem again with Mathlib definitions only (`Audit.restated`), so a reader can judge it without the definitions of this project. It is proved from `anderson_main` and leaves out part 3. `Audit.restated_witness` shows that the statement is not vacuous. The file is not part of the proof, no module imports it, and `lake build` does not build it. It was written by an AI system in an audit of an earlier copy of this code. After the build:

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

In comments, "the spectral paper" is the paper named in `CITATION.cff`. Section and statement numbers refer to its preprint of 2026.

The proof has three large parts, and many file names begin with their short names:

- `GapA…` (Part A in comments): the random trials on the tiles, the sweep over all tiles and the resets.
- `GapB…` (Part B): the clearing of pending sites, called "heat" in the code.
- `GapC…` (Part C): the simultaneous commit and the geometry of the pending sites.

The word "Gap" does not mark a missing step.

"Repaired" in names such as `MasterRepair3Final.lean` and `FullAssemblyRepaired3.lean` marks the version of the inputs that the final proof uses. The first version, `StageReplayInputs`, asks for too much, as `GapCObstruction.lean` shows. It is still in the code, because later files use parts of it. `anderson_main` does not have it as a hypothesis.

`AndersonTools/` contains general lemmas on martingales and traces, and the numerical constants of the proof. The ending `Par` marks these constants (parameters), such as `deltaPar`.
