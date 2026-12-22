# The three-dimensional Anderson model with random signs: Lean 4 proofs

By Silas Hokanson, with GPT 6.3 Astra, Gemini Neon and Claude. See [Use of AI](#use-of-ai).

The three-dimensional Anderson model describes a quantum particle on the lattice ℤ³ in a random environment. Here the environment is the simplest one, an independent random sign at each site. On ℓ²(ℤ³) let

(H_σ f)(x) = −Σ_{|h|₁ = 1} f(x + h) + σ X_x f(x),

where the X_x are independent and equal to 1 or −1 with probability 1/2 each. Without disorder (σ = 0) the spectrum is [−6, 6].

This repository contains Lean 4 proofs of the following results for weak disorder. In each of them a compact energy interval J inside (−6, 6) is given first. There is then a threshold σ₀ > 0, and the disorder σ is any fixed number with 0 < σ < σ₀. It does not tend to zero.

## Main results

**1. Quantum diffusion for random signs** ([`diffusion/`](diffusion/), theorem `diffusion_main`). There is a deterministic function D(E) > 0 of the energy such that every wave packet with energies near J spreads diffusively. At time T, its position divided by √T has a distribution that converges to a mixture of centered Gaussian laws with variance 2D(E) in each coordinate, weighted by the energies of the packet. The convergence is in probability with respect to the random signs, as T → ∞.

**2. At least linear growth** ([`diffusion/`](diffusion/), theorem `diffusion_finite`). The function D is bounded. For a packet of norm one, the mean square displacement at time T is at least (6D̄ − δ)T with probability tending to one, for each δ > 0. Here D̄ > 0 is the average of D over the energies of the packet. There are packets for which the mean square displacement is finite at all times.

The written proof of results 1 and 2 is in [`diffusion/paper/`](diffusion/paper/) ([PDF](diffusion/paper/main.pdf)).

**3. Extended states for random signs** ([`spectrum/`](spectrum/), theorem `anderson_main`). Almost surely, the spectrum of H_σ in an open interval around J is purely absolutely continuous, and it fills this interval. There are no bound states at these energies. The written proof is in [`spectrum/paper/`](spectrum/paper/) ([PDF](spectrum/paper/main.pdf)).

**What is new, and what others have done.** Our results are for random signs. Extended states in this model were obtained before for other kinds of disorder, for example by OpenAI (uniform), Barez and Long (Gaussian) and Henriksson (bounded densities). Goel proved diffusion for uniform disorder: a Gaussian profile as the disorder tends to zero, and spreading on the scale √T at fixed disorder. These are recent preprints. Both papers discuss them and further work, with references.

The exact statements are in the README of each folder.

## What is not claimed

- No value for the threshold σ₀, and no formula for D(E).
- Nothing for strong disorder, or for energies near or beyond ±6.
- Nothing about localization or a mobility edge.
- No upper bound for the mean square displacement that is linear in T, and so not its exact growth.
- Result 1 holds for packets with energies near J, not for a particle that starts at a single site.
- Only random signs in dimension three. Other authors have results for other laws, and there is earlier Lean code for some of them. See [`spectrum/README.md`](spectrum/README.md).

## Checking the proofs

Each folder is a separate Lean project. With [`elan`](https://github.com/leanprover/elan) installed, run in the folder:

```
lake exe cache get
lake build
```

The proofs use no axioms beyond the three standard ones of Lean and Mathlib (`propext`, `Classical.choice`, `Quot.sound`) and contain no `sorry`. The README of each folder says how to check this, and how to compare the Lean statement with the theorem without reading the proof.

## Use of AI

This work was produced by AI systems. The original proofs were written mainly by GPT 6.3 Astra, with contributions by Gemini Neon.

- **Extended states.** GPT 6.3 Astra wrote most of the paper, with contributions by Gemini Neon. Claude updated its discussion of related work and its bibliography. The Lean proof was written by Gemini Neon and Claude.
- **Diffusion.** Claude wrote the text of the paper and the Lean proof. The Lean proof builds on the one for extended states.

Silas Hokanson directed the work through custom agentic tooling. The work has not undergone human review. Lean checks the proofs of the theorems as they are stated in Lean, but it does not check that these statements are equivalent to the results in the papers.

## License and citation

The code is under the MIT license, and the papers are under CC BY 4.0. If you use them, please cite the papers as described in [`CITATION.cff`](CITATION.cff).
