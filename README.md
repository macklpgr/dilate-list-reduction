# From many coefficient lists to all sums of dilates

Mack Grenfell · 29 December 2026, revised 30 December · [Revised paper](paper/main.pdf) · [TeX](paper/main.tex) · [Previous edition](https://hexagonmath.org/2612.11462v2) · [Interactive example](https://onlytheorems.com/paper/dilate-list-reduction)

Let A be a nonempty finite set in an abelian group, with K = |A + A| / |A|. A list v of k integers gives a sumset S(v) by choosing a separate element of A at each position, multiplying it by the corresponding coefficient, and adding the results.

For k ≥ 1 and C ≥ 0, call v **good** if its entries are in [0, 2ᵏ) and |A + S(v)| ≤ |A| K^(Ck). There are 2^(k²) ordered lists to test. Write G for the number that pass.

## What changed in v1.2.0

**One subset works for all the lists.** For k ≥ 2 and log K ≥ k³, Theorem 4 finds a nonempty subset B of A with doubling K_B between K and K raised to an absolute constant. Its size is at most K_B raised to log₂(4k). For each signed list at once, the growth ratios |A + S_A(λ)| / |A| and |B + S_B(λ)| / |B| differ by a factor of at most K^O(k). The subscript indicates which set supplies the independent choices. Theorem 4 applies to integers and torsion-free abelian groups. Theorem 6 proves the same assertion in groups of prime exponent, uniformly in the prime.

Consequently it suffices to establish the corresponding count in the table below on sets satisfying those two size and doubling restrictions. Corollary 5 gives the integer case. In groups of prime exponent use the second count. The proof samples a box in a finite group and controls rank losses of random matrices by estimates for shorter lists.

Theorem 3 improves the torsion-free exponent to O((1+C)k/c) with an absolute constant. Using the previous progression lemma with two short correction rows already gives O(k/c+Ck/c²). Ranking the letters by entropy cost allows the threshold to vary with the number of usable letters.

These additions are written proofs, checked by other Codex agents. Bukh’s unrestricted linear bound remains open.

## Theorem 1 in Lean

Both parts of Theorem 1 have end-to-end proofs in Lean. They apply to every signed list λ of length k with |λᵢ| ≤ 2ᵏ, including zero, repetitions and both endpoints.

| Setting | Sufficient count | Upper bound for \|S(λ)\| |
| --- | --- | --- |
| Integers or any torsion-free abelian group, 0 < c ≤ 1 | G ≥ 2^(ck²) | \|A\| K^(F(c)(1+C)k) |
| Any abelian group, 0 < η ≤ 1 | G ≥ 2^(k² − k^(2−η)) | \|A\| K^(22000(1+C+1/η)k) |

Here n = ⌈16/c⌉, s = n + (n+3)325·3ⁿ and F(c) = 1 + 8000/c + s(1002 + 8/c). These constants are uniform in k and K, including K = 1. At a fixed length the first implication only needs injectivity of multiplication by the positive integers below 2ᵏ.

**Whether enough good lists always exist remains open.** This is a reduction of [Bukh’s Question 14](https://arxiv.org/pdf/0711.1610#page=13). A uniform bound at length k+1 would make every list good after doubling the exponent constant, by putting 1 before the list. The remark about divergent sequences on page 1 is a prose consequence.

## An example

Take A = {0, 1, 2}, k = 2 and C = 1. Then K = 5/3 and the upper limit for |A + S(v)| is 25/3. Exactly six pairs qualify, namely (0,0), (0,1), (1,0), (0,2), (2,0) and (1,1). The two orders count separately. For (1,1), independent choices give five sums before the extra copy of A and seven after it.

## Lean proof

The declarations below are in the namespace `Reduction`. [CheckReduction.lean](lean/CheckReduction.lean) prints the definitions, statements and axiom reports.

- [Good](lean/Reduction/Good.lean) defines `goodLists` and proves `card_unsigned`, `sumset_one`, `zero_good` and `all_good`.
- [Extract](lean/Reduction/Extract.lean) counts paths in a tree of suffixes. [Selection](lean/Reduction/Selection.lean) gives `select_rate` and `select_dense`.
- [Normalize](lean/Reduction/Normalize.lean), [Hyperplane](lean/Reduction/Hyperplane.lean), [Collision](lean/Reduction/Collision.lean) and [Centres](lean/Reduction/Centres.lean) construct the common multipliers in [represent](lean/Reduction/Represent.lean).
- [Noise](lean/Reduction/Noise.lean) and [Rows](lean/Reduction/Rows.lean) bound the cost of combining rows evaluated on the same inputs. [Rate](lean/Reduction/Rate.lean) proves `positive_rate`, `torsion_free` and `integer`.
- [Prime](lean/Reduction/Prime.lean) constructs integer identities using a prime field. [Short](lean/Reduction/Short.lean) checks the shorter coefficient estimates and their parameter choices. [Dense](lean/Reduction/Dense.lean) proves `abelian`.

The [pinned dependency](https://github.com/macklpgr/sums-of-dilates/tree/7a94481005e86644f5a9431b2d10b407f552f1c7/lean) from [Sharp leading exponents for sums of dilates](https://hexagonmath.org/2612.10376) supplies finite entropy, `Projections.Dilate.Many.entropy` (including an independent background) and `Many.log_size` (the comparison with cardinality). That library includes adaptations from [C3bRecord](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125) under the MIT licence. Its notices remain in the upstream files. The written proof uses a representative argument for the comparison and cites Bukh for a single multiplier. Lean uses the upstream collision argument and the one-entry entropy bound.

With Lean and Mathlib 4.33.1, from a fresh checkout, run

```sh
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
lake env lean -DwarningAsError=true CheckReduction.lean
lake env leanchecker -v Reduction CheckReduction Projections
```

The [audit](lean/audit-output.txt) reports only `propext`, `Classical.choice` and `Quot.sound`. After the clean build, [kernel replay](lean/replay-output.txt) checked 16 local modules and the 69 imported Projections modules against their imports. The replay order can vary.

## Examples and manuscript

Run `python3 -B check/checks.py` at the repository root and compare with [check/output.txt](check/output.txt). These are finite tests, including the example above, both signed endpoints, the case K = 1, integer lifts and a thirteen-residue example. The entropy comparisons use a tolerance of 1e-11. No Lean proof relies on Python.

To reproduce the additional checks, run the following at the repository root.

```sh
for test in rates boxes prime thinning
do
  python3 -B "check/$test.py"
done | diff - check/reduction-output.txt
```

These small examples exercise the weighted paths and correction rows, the conditional collision argument, omitted coordinates in two fields, signed rounding and the energy of a random subset. The rank and energy counts are exact. Numerical entropy and parameter checks supplement the proofs. None verifies an asymptotic claim by itself.

The release asset `source.zip` contains `main.tex`. Extract it and run `SOURCE_DATE_EPOCH=1798588800 tectonic main.tex` with Tectonic 0.17.0. The tagged repository contains the full Lean package and tests.

## Authorship and review

OpenAI Codex, directed by Mack Grenfell, developed the mathematics, wrote the paper and Lean proofs and ran the checks. Other Codex agents reviewed the original argument and the revised proof. No person has checked the proofs. This preprint has not been peer reviewed.

The [code](LICENSE) is under the MIT licence and the [paper](paper/LICENSE) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
