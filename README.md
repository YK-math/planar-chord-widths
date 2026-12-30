# Fixed-direction width measurements for planar chord measures near the disc

Lean 4 proofs about the identification of planar convex bodies close to a disc from their chord measure together with
finitely many widths. At certain exponents `q` (the *resonant* exponents, one for each even degree `j ≥ 2`) the chord measure
alone is not enough. The widths in `k` fixed directions, the same for all resonant exponents, identify the bodies in a
neighbourhood of the discs of size `q^(-γ_k)` with

    γ_k = 3/2 + 1/(2(k-1)),

if the directions are chosen well, and no choice of `k` directions allows a smaller exponent. The accompanying paper,
*Identification of planar convex bodies near a disc from the chord measure and widths in fixed directions*, is not
included here and has not been posted yet. Its numbered theorems are the theorems listed below.

The repository also treats all exponents `q ≥ 7`, errors in the chord measure and in the widths, the order of each term in the
error bounds, and the bodies near a disc which have the chord measure of the disc.

**The theorems listed below are proved without further hypotheses.** No values are given for most of the constants.

## Setting

For a planar convex body `K` let `h_K` be the support function, `w_K(θ) = h_K(θ) + h_K(θ + π)` the width, and
`F_q(K)` the unnormalised chord measure: the image under the Gauss map of the measure with density
`(q(q-1)/π) ∫_K |x - y|^(q-3) dy` with respect to arclength on the boundary. The bodies are centred by the condition that the
first harmonic of `h_K` vanishes; every body has exactly one such translate. The distance from the discs is measured by
`Δ(K) = log (max h_K / min h_K)`.

*Identification at `q` at scale `δ`* means: two centred bodies with `Δ ≤ δ`, with the same chord measure and with the same
widths in the given directions, are equal. The whole chord measure is known, or known up to an error in the bounded Lipschitz
norm, not only finitely many numbers derived from it.

## Results

### Fixed directions and exact data

| Lean theorem (`FixedWidths.`) | Statement |
|---|---|
| `existsUnique_resonant_bounds` | For every even `j ≥ 2` there is exactly one resonant exponent `q`, and `j² < q ≤ 2j² - 1`. |
| `exists_two_widths` | Two widths identify the bodies if `2 j³ δ ≤ κ |sin(j(θ₁ - θ₀))|`, where `κ` does not depend on `j`, `δ` or the directions. |
| `local_threshold` | For `k` given distinct directions, large `j` and `δ ≤ a/j³`, let `r_j` be the largest distance of the numbers `j(θ_i - θ_0)/π` from the integers. If `r_j > C j³ δ`, the bodies are identified. If `r_j ≤ c j³ δ`, there are two origin-symmetric bodies with the same chord measure and the same `k` widths which are not similar; their support functions lie between `1/2` and `3/2`, and the distance of these functions stays above `c'δ` after all scalings, rotations and reflections. |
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

### One observation, and all exponents

An even degree `j` is *nearest to resonance* at `q` if `j²/2 ≤ q ≤ 5j²`, `|Φ_j(q)| ≤ 6j`, and `2|Φ_l(q)| ≥ |l² - j²|` for all other
even `l`, where `Φ_l(q)` is the factor by which the linearisation at the disc multiplies the harmonics of degree `l`. At a resonant
exponent `Φ_j(q) = 0`. The number `S = r_j + |Φ_j(q)|/j` is the strength with which the harmonics of degree `j` are observed.

| Lean theorem (`FixedWidths.`) | Statement |
|---|---|
| `one_observation_fails` | At every resonant exponent, for `δ ≤ a/j³` and for every continuous real function `Ψ` of the support function, there are two origin-symmetric bodies with the same chord measure and the same value of `Ψ` which are not similar. The pair depends on `Ψ`. In particular one width is not enough. |
| `determines_iff_resonance`, `determinesSim_iff_resonance` | At one resonant exponent, some neighbourhood of the discs is identified (also: up to similarity) if and only if `r_j ≠ 0`. |
| `exists_nearest` | Every `q ≥ 7` has a nearest even degree. |
| `threshold_all` | For distinct directions, all `q ≥ 7` and `δ ≤ a/j³`: the bodies are identified if `S ≥ C j³ δ`, and there are two bodies with the same data which are not similar if `S ≤ c j³ δ`. |

### Errors

`R_K` is the radius of the disc whose chord measure has the same total mass as that of `K`. The normalised widths and support
functions are those of `K/R_K`, and the normalised chord measures are probability measures. Their distance `ε` is measured in the
bounded Lipschitz norm, `w` bounds the errors of the normalised widths, and `j³ δ ≤ κ S`.

| Lean theorem (`FixedWidths.`) | Statement |
|---|---|
| `exists_normal_error_all` | The normalised widths differ by at most `C(w + ε)/S` in all directions, and the normalised support functions by at most `C((1 + j⁴δ) w/S + (j² + 1/S) ε)`, with absolute constants. |
| `exists_original_scale_all` | The same in the original scale, with an additional multiple of the difference of `R_K` and `R_L`. |
| `exists_bl_error_all` | The same for the measures and widths without normalisation. |
| `exists_robust_all_exponents` | One configuration of directions for all `q ≥ 7` and all numbers of missing and false readings with `h ≥ 2`, together with errors. |
| `exists_isChordMeas` | The chord measure of a body near a disc is a finite Borel measure. |
| `sharp_upper`, `sharp_lower_lim` | At a resonant exponent and equal chord measures, errors of the widths are amplified by a factor which tends to `1/λ` as `δ → 0`, where `λ` is the least value over `φ` of `max_i |cos(jθ_i - φ)|`. |
| `measure_amplification_all` | The factor `1/S` in front of `ε` is necessary, up to a constant which depends on the directions. |
| `supp_amplification` | The factor `(1 + j⁴δ)/S` in front of `w` is necessary at resonant exponents, even if the chord measures are equal. |
| `exists_noise_supp_sharp` | The factor `j²` in front of `ε` is necessary, even if all widths are known. |

### Bodies with the chord measure of the disc

| Lean theorem (`FixedWidths.`) | Statement |
|---|---|
| `eq_disc_of_le` | At a resonant exponent and slightly below it, the disc is the only body near it with its chord measure. |
| `classification_above` | Slightly above, these bodies are the disc and the rotated copies of one body which is not similar to a disc. |
| `boundary` | The noncircular bodies occur for `0 < Φ_j(q) ≤ (-κ_j/4) δ²`, up to factors `1 ± ε`, with an explicit number `κ_j`. |
| `kappa_first_root`, `kappa_bounds` | `κ_2 = -63/10`, and `-2j⁶ ≤ κ_j ≤ -j⁶/40`. |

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
  data as the number of directions grows. Here the number of directions is fixed and the chord measure is available in addition.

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
| `FarPair κ K L` | origin-symmetric bodies near the unit disc whose support functions stay at distance `κ` after all scalings, rotations and reflections |
| `Nearest j q` | `j` is nearest to resonance at `q` |
| `obsv θ j` | the number `λ` |
| `IsChordMeas q K μ` | `μ` is the chord measure of `K` as a finite Borel measure |
| `BLClose μ ν E` | the bounded Lipschitz distance of `μ` and `ν` is at most `E` |
| `probOf μ`, `chordRadius q K` | the probability measure proportional to `μ`, and `R_K` |
| `CommonRecordTol x y w a b` | the same as `CommonRecord`, where entries count as false if they are off by more than `w` |
| `kappa q j` | the number `κ_j` |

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
- **One observation.** The construction gives a closed curve of pairs of bodies along which the two bodies change places, and the
  intermediate value theorem applies. (`Loop.lean`, `LoopFam.lean`, `LoopMain.lean`, `Grid.lean`)
- **All exponents `q ≥ 7`.** The multiplier of the nearest degree need not vanish. It enters the upper estimate as a further
  observation, and the construction as a further term. (`Nearest.lean`, `LowerNear.lean`, `GridNear.lean`, `BLFree.lean`,
  `Threshold.lean`)
- **Errors.** The low frequencies are tested against explicit kernels, and the high frequencies are bounded first in `L¹` and then
  in the maximum norm. (`BLLow.lean`, `BLHigh.lean`, `BLIter.lean`, `BLMain.lean`, `BLNormal.lean`, `BLRobust.lean`)
- **Sharpness.** Explicit pairs of bodies. (`Sharp.lean`, `MeasureSharpNear.lean`, `AmpMain.lean`, `DiscPair.lean`)
- **The disc.** A body with the chord measure of the disc is smooth and symmetric. The equation is reduced to one scalar equation,
  whose cubic coefficient is computed. (`DiscReg.lean`, `DiscSym.lean`, `CubicMain.lean`, `DiscOrbit.lean`, `DiscBoundary.lean`,
  `CubicSign.lean`)

`docs/statement-map.md` lists the steps with the corresponding theorems.

## What is not formalized or not claimed

- No numerical values of most constants. The constants in `local_threshold`, `threshold_all` and `measure_amplification_all`
  depend on the directions.
- Between the two cases of `local_threshold`, and of `threshold_all`, there is a range of `δ` in which nothing is said.
- For data other than those of the disc the bodies with given data are not described.
- In `one_observation_fails` the pair of bodies depends on the observation.
- Bodies far from the discs, exponents below seven, and dimensions three and higher are not treated.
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
