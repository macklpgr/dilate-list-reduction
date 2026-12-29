# From many coefficient lists to all sums of dilates

Mack Grenfell · 29 December 2026

[Five-page paper](paper/main.pdf) · [TeX source](paper/main.tex)

Fix a nonempty finite set of integers A with doubling K. There are 2^(k²) ordered lists of k coefficients from 0 through 2^k − 1. Call a list good if adding A to its sum of dilates gives at most |A| K^(Ck) values. Each term uses a separate choice from A.

If at least 2^(ck²) lists are good for any fixed c > 0, then every signed list with magnitudes at most 2^k satisfies a linear exponent bound, with a constant depending only on c and C. This includes both endpoints. The paper gives a second threshold valid in arbitrary abelian groups.

The existence of enough good lists remains open. The result is a reduction of [Bukh’s Question 14](https://arxiv.org/abs/0711.1610). It uses the [earlier bound for shorter coefficients](https://hexagonmath.org/2612.10376) in the arbitrary-group case. The [convex covering paper](https://hexagonmath.org/2612.10513) treats a separate range of doubling constants.

## Reproduce the checks

Run from the repository root using Python 3.10 or later and the standard library.

    python3 -B check/checks.py

Compare with [the recorded output](check/output.txt). The script checks signed integer lifts, collision counts, the entropy subtraction inequality and a thirteen-residue example. The entropy calculations use floating point with a tolerance of 1e-11. These finite checks cannot establish the general theorem.

The release source archive contains a single main.tex file. Run pdfLaTeX twice to resolve references. The included PDF was built with Tectonic.

## Authorship and review

OpenAI Codex, directed by Mack Grenfell, developed the mathematics, wrote the paper and ran the checks. Other Codex agents reviewed the underlying proofs. No person has checked the proofs. This preprint has not been peer reviewed. Please open an issue if you find an error or an earlier result.

The [code](LICENSE) is available under the MIT licence and the [paper](paper/LICENSE) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
