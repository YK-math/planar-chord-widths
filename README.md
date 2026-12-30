# Fixed-direction width measurements for planar chord measures near the disc

Lean 4 proofs about the identification of planar convex bodies close to a disc from their chord measure together with
finitely many widths. At certain exponents `q` (the *resonant* exponents, one for each even degree `j ≥ 2`) the chord measure
alone is not enough. The widths in `k` fixed directions, the same for all resonant exponents, identify the bodies in a
neighbourhood of the discs of size `q^(-γ_k)` with

    γ_k = 3/2 + 1/(2(k-1)),

if the directions are chosen well, and no choice of `k` directions allows a smaller exponent. The accompanying paper,
*Identification of planar convex bodies near a disc from the chord measure and widths in fixed directions*, is not
included here and has not been posted yet. Its Theorems 1.1 to 1.5 are the theorems listed below.

**The theorems listed below are proved without further hypotheses.** Only exponents are determined. No values are given for the
constants.

## Setting

For a planar convex body `K` let `h_K` be the support function, `w_K(θ) = h_K(θ) + h_K(θ + π)` the width, and
`F_q(K)` the unnormalised chord measure: the image under the Gauss map of the measure with density
`(q(q-1)/π) ∫_K |x - y|^(q-3) dy` with respect to arclength on the boundary. The bodies are centred by the condition that the
first harmonic of `h_K` vanishes; every body has exactly one such translate. The distance from the discs is measured by
`Δ(K) = log (max h_K / min h_K)`.

*Identification at `q` at scale `δ`* means: two centred bodies with `Δ ≤ δ`, with the same chord measure and with the same
widths in the given directions, are equal. The whole chord measure is known, not only finitely many numbers derived from it.

## Results

| Lean theorem (`FixedWidths.`) | Statement |
|---|---|
| `existsUnique_resonant_bounds` | For every even `j ≥ 2` there is exactly one resonant exponent `q`, and `j² < q ≤ 2j² - 1`. |
| `exists_two_widths` | Two widths identify the bodies if `2 j³ δ ≤ κ |sin(j(θ₁ - θ₀))|`, where `κ` does not depend on `j`, `δ` or the directions. |
| `local_threshold` | For `k` given distinct directions, large `j` and `δ ≤ a/j³`, let `r_j` be the largest distance of the numbers `j(θ_i - θ_0)/π` from the integers. If `r_j > C j³ δ`, the bodies are identified. If `r_j ≤ c j³ δ`, there are two origin-symmetric bodies with the same chord measure and the same `k` widths which are not similar; the distance of their support functions stays above `c'δ` after all scalings, rotations and reflections. |
| `identifiesAt_gammaExp_iff` | There is one constant `b > 0` such that the bodies are identified at scale `b q^(-γ_k)` at all resonant exponents, if and only if `inf j^(1/(k-1)) r_j > 0` over all even `j ≥ 2`. |
| `exists_identifiesAt` | There are directions with this property for every `k ≥ 2`. |
| `isLeast_gammaExp` | `γ_k` is the least exponent that is possible for `k` distinct directions. |
| `exists_not_similar_of_lt_gammaExp` | For every configuration of `k` distinct directions, every `γ < γ_k` and every `b > 0`, there are arbitrarily large resonant exponents `q` and two bodies with `Δ ≤ b q^(-γ)` with the same data which are not similar. |
| `robustAt_gammaExp_iff` | Suppose that at most `a` of the `k` readings are missing and at most `b` are false, at unknown places, and let `h = k - a - 2b ≥ 2`. Identification at scale `c q^(-γ_h)` at all resonant exponents holds if and only if every choice of `h` of the directions satisfies the condition above. |
| `exists_robust_all` | For every `k` there is one configuration, and one constant, for all `a`, `b` with `h ≥ 2` at the same time. |
| `not_robust_of_lt_gammaExp` | No configuration admits an exponent below `γ_h`. |
| `not_robust_of_le_one` | If `h ≤ 1`, identification fails for every configuration at all large resonant exponents, on every neighbourhood of the discs. |

In the statements about missing and false readings the numbers `a` and `b` are bounds that are known in advance. They are not
estimated from the data.

## Relation to earlier work

- **E. Lutwak, D. Xi, D. Yang and G. Zhang**, *Chord measures in integral geometry and their Minkowski problems*
  ([arXiv:2502.08082](https://arxiv.org/abs/2502.08082)), introduce the chord measures and ask about uniqueness in the Minkowski
  problem. In the plane the density used here is the one of their definition.
- **Simultaneous approximation.** That badly approximable vectors give the best common rate for several channels is a known
  principle in linear inverse problems, see **M. Pensky and T. Sapatinas**
  ([arXiv:1102.2298](https://arxiv.org/abs/1102.2298)). Badly approximable vectors and the avoidance of hyperplanes are treated in
  much greater generality by **R. Broderick, L. Fishman, D. Kleinbock, A. Reich and B. Weiss**
  ([arXiv:1106.1621](https://arxiv.org/abs/1106.1621)). The existence results needed here are proved directly.
- **Counting of missing and false readings.** That one false reading costs as much as two missing ones is the usual count for
  codes that correct errors and erasures.
- **Reconstruction from finitely many directions.** **R. Gardner, M. Kiderlen and P. Milanfar**
  ([arXiv:math/0608011](https://arxiv.org/abs/math/0608011)) study the reconstruction of bodies from noisy support or brightness
  data as the number of directions grows. Here the number of directions is fixed and the chord measure is known in addition.

What is new here, to the knowledge of the author, is the nonlinear part: the scale `j³δ` for pairs of bodies with the same chord
measure, and the construction of one pair of bodies which are not similar and agree in all `k` widths. No complete search of the
literature has been made, and no priority is claimed.

## Statements in Lean

| Lean | Meaning |
|---|---|
| `IsBody K` | `K` is compact and convex and has interior points |
| `supp K θ`, `width K θ` | support function and width in the direction `(cos θ, sin θ)` |
| `Centered K` | the first harmonic of the support function vanishes |
| `deviation K` | `Δ(K)` |
| `chordMeasure q K η` | `F_q(K)` of the set `η` of outer normals |
| `SameChord q K L` | the chord measures agree on all Borel sets |
| `Admissible δ K` | a centred body with `Δ(K) ≤ δ` |
| `IsResonant j q` | `q` is the resonant exponent of the even degree `j` |
| `resonance θ j` | the number `r_j` |
| `BadlyApproximable θ` | `inf j^(1/(k-1)) r_j > 0` over the even `j ≥ 2` |
| `Determines`, `IdentifiesAt` | identification at one exponent, and at all resonant exponents at scale `b q^(-γ)` |
| `CommonRecord x y a b` | the lists `x`, `y` of true values are both consistent with one record with at most `a` missing and, for each of them, at most `b` false entries |
| `Similar K L` | some similarity of the plane maps `K` onto `L` |

A centred body contains the origin in its interior (`Centered.supp_pos`), so the logarithm in `Δ(K)` is that of a positive number
for all bodies in the statements.

## Method

- **Multipliers and exponents.** The linearisation of the chord measure at the disc multiplies the `l`-th harmonic by a factor
  `Φ_l(q)`. For even `j` this factor has exactly one zero. The other factors have uniform lower bounds, also those of odd degree.
  (`Roots.lean`, `OddMult.lean`, `DiscMult.lean`, `Trig.lean`)
- **Two bodies with the same data.** The two resonant components and their complement are solved for together. A mixed
  second-order coefficient, which is computed exactly, does not vanish at the resonant exponent. A right inverse of a matrix of
  Vandermonde type adjusts all `k` widths at once, and a contraction argument solves the nonlinear system.
  (`Mixed.lean`, `Modes.lean`, `Lambda.lean`, `Remainder.lean`, `Vandermonde.lean`, `Solve.lean`, `Construct.lean`, `LowerMain.lean`)
- **No similarity.** The two bodies have opposite coefficients at the frequency `j` and almost equal coefficients at `5j`. No
  rotation or reflection matches both. (`Far.lean`, `Similar.lean`)
- **Identification.** General bodies are smoothed by convolution with positive trigonometric kernels, and the weak continuity
  of the chord measure carries the equality of the measures over to the limit. A trilinear estimate, whose constants do not
  depend on `q`, shows that the difference of the two support functions is at most half of any bound that it satisfies.
  (`WeakF.lean`, `Trilin.lean`, `EInf.lean`, `Interp.lean`, `Dominate.lean`, `Contract.lean`, `Upper.lean`)
- **All exponents.** The threshold at one exponent is combined with simultaneous approximation along even integers.
  (`Approx.lean`, `Scale.lean`, `Main.lean`)
- **Missing and false readings.** A counting argument reduces this case to sub-configurations. One configuration for all of them
  is found by avoiding hyperplanes. (`Readings.lean`, `Robust.lean`, `Avoid.lean`, `Erasures.lean`)

`docs/statement-map.md` lists the steps with the corresponding theorems.

## What is not formalized or not claimed

- No numerical values of the constants, and no uniformity in `k` or in the angles between the directions.
- Between the two cases of `local_threshold` there is a range of `r_j / (j³δ)` in which nothing is said.
- Errors in the chord measure or in the widths are not treated. All readings that are not missing or false are exact.
- It is not shown that one width, or one other real observation, is insufficient when it may depend on the exponent.
- Bodies far from the discs, exponents which are not resonant, and dimensions three and higher are not treated.
- The relation between chord measures and the first variation of chord integrals is not formalized. The measures are defined by
  their integral formula.

## Files

- `Challenge.lean`: the definitions and the statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `FixedWidths/`: the development, using only Mathlib.
- `FixedWidths/Defs.lean`: the definitions used in the statements, the same as in `Challenge.lean`.
- `FixedWidths/Weak/`: the weak continuity of the chord measure. These files are taken from the project
  [planar-chord-packing](https://github.com/YK-math/planar-chord-packing) of the same author, with small changes.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.
- `docs/statement-map.md`: the steps of the proof and the corresponding theorems.
- `scripts/`: checks of the sources and of the statements.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is not used.
To check the Lean proofs, run `lake exe cache get` and `lake build`. On Linux with `bwrap`, `bash scripts/verify-comparator.sh`
compares `Solution.lean` with `Challenge.lean` and rechecks the proofs with the kernels of the Lean distribution.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The theorems and a first informal proof were generated with the AI system GPT-6.3 Astra at the request of the author.
Claude Opus 5.6 (Anthropic) checked and reworked the argument, wrote the Lean statements and proofs, and prepared this
repository. In particular the proof of identification for general bodies differs from the informal proof. No human expert has
reviewed the work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
