# The three-dimensional Anderson model with random signs: Lean 4 proofs

By Silas Hokanson, with GPT 6.3 Astra, Gemini Neon and Claude. See [Use of AI](#use-of-ai).

The three-dimensional Anderson model describes a quantum particle on the lattice ℤ³ in a random environment. Here the environment is the simplest one, an independent random sign at each site. On ℓ²(ℤ³) let

(H_σ f)(x) = −Σ_{|h|₁ = 1} f(x + h) + σ X_x f(x),

where the X_x are independent and equal to 1 or −1 with probability 1/2 each. Without disorder (σ = 0) the spectrum is [−6, 6].

This repository contains Lean 4 proofs of the following results for weak disorder. In each of them a compact energy interval J inside (−6, 6) is given first. There is then a threshold σ₀ > 0, and the disorder σ is any fixed number with 0 < σ < σ₀. It does not tend to zero.

## Main results

**In short:** for random signs at weak, fixed disorder, wave packets with energies inside the band spread diffusively as T → ∞. The limiting shape, the exact growth rate and the conductivity limit are all given by one diffusion coefficient D(E).

To our knowledge, the following had not been proved before at fixed disorder on ℤ³, for random signs or for any other kind of disorder:

- the limiting shape of the position distribution as T → ∞ (result 1),
- the exact linear growth of the mean square displacement (result 2),
- the limit of the averaged Kubo–Greenwood conductivity (result 2).

This rests on a search of public sources on 22 December 2026.

**1. Quantum diffusion for random signs** ([`diffusion/`](diffusion/), theorem `diffusion_main`). There is a deterministic function D(E) > 0 of the energy such that every wave packet with energies near J spreads diffusively. At time T, its position divided by √T has a distribution that converges to a mixture of centered Gaussian laws with variance 2D(E) in each coordinate, weighted by the energies of the packet. The convergence is in probability with respect to the random signs, as T → ∞.

**2. Exact linear growth for smooth packets, and conductivity** ([`diffusion/`](diffusion/), theorem `exact_diffusion`). A *smooth packet* is a finite sum of vectors F(H_σ)w, where F is a smooth function of the energy that is zero outside a compact subset of an open interval around J, and w is a fixed vector of finite support. Let X_T be the second moment of its position at time T. This is the mean square displacement if the packet has norm one. Then X_T/T converges to 6 ∫ D dμ as T → ∞, with the function D of result 1, where μ is the distribution of the energies of the packet (its spectral measure). The convergence is in mean and in probability with respect to the random signs.

With the same function D, the Kubo–Greenwood conductivity in a fixed direction, averaged over the signs and with the energies smeared out on a scale η, converges to ρ(E)D(E) as η → 0, up to physical constants. Here ρ is the density of states. The convergence is in mean over the energies (in L¹) on compact subsets of the interval.

**3. At least linear growth for general packets** ([`diffusion/`](diffusion/), theorem `diffusion_finite`). The function D is bounded. For every packet of norm one with energies near J, smooth or not, the mean square displacement at time T is at least (6D̄ − δ)T with probability tending to one, for each δ > 0. Here D̄ > 0 is the average of D over the energies of the packet. There are packets for which the mean square displacement is finite at all times.

The written proof of results 1 to 3 is in [`diffusion/paper/`](diffusion/paper/) ([PDF](diffusion/paper/main.pdf)): Theorem 1.1 for result 1, Theorems 1.5 and 1.6 for result 2, Theorem 1.2 for result 3.

**4. Extended states for random signs** ([`spectrum/`](spectrum/), theorem `anderson_main`). Almost surely, the spectrum of H_σ in an open interval around J is purely absolutely continuous, and it fills this interval. There are no bound states at these energies. The written proof is in [`spectrum/paper/`](spectrum/paper/) ([PDF](spectrum/paper/main.pdf), [Hexagon 2612.05938](https://hexagonmath.org/2612.05938v1)).

**What is new, and what others have done.** Our results are for random signs. Extended states in this model were obtained before for other kinds of disorder, for example by OpenAI (uniform), Barez and Long (Gaussian) and Henriksson (bounded densities). Goel proved diffusion for uniform disorder: a Gaussian profile as the disorder tends to zero, and spreading on the scale √T at fixed disorder. Bassett ([Hexagon 2612.05921](https://hexagonmath.org/2612.05921v1)) considers a particle that starts at a single site, for uniform disorder of fixed weak strength. The preprint states that at all late times t a positive fraction of the disorder-averaged probability is at distances of order √t. These are recent preprints. The papers here discuss them and further work, with references.

The exact statements are in the README of each folder.

## Scope

The results are for random signs in dimension three, at weak disorder, and for energies inside the band (−6, 6). Results 1 to 3 are about wave packets with energies near J, not about a particle that starts at a single site, and exact growth is for smooth packets. The convergence is in probability or in mean. The threshold σ₀ and the function D are shown to exist, without explicit formulas. Strong disorder, localization and the mobility edge are different questions and are not treated here. The README of each folder gives the precise limits of its theorems.

## Checking the proofs

Each folder is a separate Lean project. With [`elan`](https://github.com/leanprover/elan) installed, run in the folder:

```
lake exe cache get
lake build
```

The proofs use no axioms beyond the three standard ones of Lean and Mathlib (`propext`, `Classical.choice`, `Quot.sound`) and contain no `sorry`. The README of each folder says how to check this, and how to compare the Lean statement with the theorem without reading the proof.

On 22 December 2026 all 1062 modules of `diffusion/` were compiled in one run, from a folder without compiled files of the project and with a compiled copy of Mathlib. There were no errors, and one warning about a Mathlib module that has a new name. Lean's separate checker `leanchecker` then accepted all 1062 modules. Mathlib itself was not checked again.

## Changes since v1

- `diffusion/` now also proves result 2, exact linear growth and conductivity. This adds 137 Lean modules. The 925 modules of v1 are unchanged, and so are its theorems `diffusion_main` and `diffusion_finite`.
- The diffusion paper has the new Theorems 1.5 and 1.6, with their proofs in Sections 13 and 14 and Appendices B to G. The theorems of v1 keep their numbers. The section on Lean is now 15 (before 13), and the one on the use of AI is now 16 (before 14).
- `diffusion/Restate.lean` also restates exact growth and conductivity.
- `spectrum/`: only links to the paper on Hexagon were added. The code and the paper are unchanged.

## Use of AI

This work was produced by AI systems. The original proofs were written mainly by GPT 6.3 Astra, with contributions by Gemini Neon.

- **Extended states.** GPT 6.3 Astra wrote most of the paper, with contributions by Gemini Neon. Claude updated its discussion of related work and its bibliography. The Lean proof was written by Gemini Neon and Claude.
- **Diffusion.** Claude wrote the text of the paper and the Lean proof. The Lean proof builds on the one for extended states.

Silas Hokanson directed the work through custom agentic tooling. The work has not undergone human review. Lean checks the proofs of the theorems as they are stated in Lean, but it does not check that these statements are equivalent to the results in the papers.

## License and citation

The code is under the MIT license, and the papers are under CC BY 4.0. If you use them, please cite the papers as described in [`CITATION.cff`](CITATION.cff).
