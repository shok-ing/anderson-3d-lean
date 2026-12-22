# The paper

*Quantum diffusion at fixed weak disorder for the three-dimensional Anderson model with random signs*, by Silas Hokanson ([ORCID 0009-0003-1817-1684](https://orcid.org/0009-0003-1817-1684)), with GPT 6.3 Astra, Gemini Neon and Claude. The paper has a section on the use of AI systems, before the references.

- `main.pdf`: the paper, also on [Hexagon, 2612.05967](https://hexagonmath.org/2612.05967v1)
- `*.tex`: its LaTeX source; build it with `pdflatex main.tex`, run three times

Theorems 1.1, 1.2, 1.5 and 1.6 are proved in Lean in the folder above, as `diffusion_main`, `diffusion_finite` and `exact_diffusion`. Lean does not check the text of the paper. The companion paper on the spectrum is in [`../../spectrum/paper/`](../../spectrum/paper/).

## License

The paper and its source (all files in this folder) are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/): free reuse, with credit. The code is under the MIT license.
