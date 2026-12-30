# Statement map

Notation: `j` is even, `q` the resonant exponent of `j`, `p = (q - 3) / 2`, `r_j` the largest distance of the numbers
`j (θ_i - θ_0) / π` from the integers, `γ_k = 3/2 + 1/(2(k-1))`. The rows marked "proved" have no hypotheses beyond those in the
Lean statement.

| Mathematical step | Lean | Status |
|---|---|---|
| Bodies, support function, width, centring, chord measure | `IsBody`, `supp`, `width`, `Centered`, `chordMeasure`, `SameChord` (`Defs.lean`) | definition |
| Every body has exactly one centred translate; its support function is positive | `existsUnique_centered`, `Centered.supp_pos` | proved |
| The chord measure of a body with twice differentiable support function has the expected density | `sameChord_of_density` (`Cone.lean`, `Arc.lean`) | proved |
| Multipliers, existence and uniqueness of the resonant exponents, gaps | `T`, `Phi`, `existsUnique_resonant_bounds`, `Phi_gap`, `Phi_ne_zero` | proved |
| Lower bounds for the multipliers of odd degree | `OddMult.lean` | proved |
| Linear and second-order terms of the density in scaled coordinates, with bounds that do not depend on `j` | `norm_opN_le`, `norm_opB_le`, `norm_opT_le`, `opF_seg` | proved |
| The mixed second-order coefficient and its sign at the resonant exponent | `mixed_two`, `response_bounds` | proved |
| Right inverse of the linear part off the resonance | `norm_Lam_le` | proved |
| All `k` widths can be adjusted at once | `exists_rightInverse` (`Vandermonde.lean`) | proved |
| Solution of the nonlinear system by contraction | `Sys.exists_solution`, `exists_jets_of_sys` | proved |
| The two bodies differ after every scaling, rotation and reflection | `far_of_jets`, `lowerFar_of_distinct` | proved |
| Weak continuity of the chord measure | `FixedWidths/Weak/WeakCont.lean` | proved |
| Equality of the chord measures gives a weak identity for the smoothed bodies | `SameChord.measure_eq`, `tendsto_F_sub` | proved |
| Trilinear estimate with constants that do not depend on `q` | `Tri.trilinear` | proved |
| Even part controlled by two widths | `Size.even_small` | proved |
| The bound for the difference improves by a factor two | `Size.rho_small`, `Size.half` | proved |
| Identification from two widths | `exists_two_widths` | proved |
| Threshold at one large resonant exponent | `local_threshold` | proved |
| Existence of badly approximable directions; good approximation along even integers for all directions | `exists_badlyApproximable`, `frequently_small` | proved |
| Criterion at all resonant exponents | `identifiesAt_gammaExp_iff` | proved |
| Existence of directions, best exponent | `exists_identifiesAt`, `isLeast_gammaExp` | proved |
| Pairs that are not similar below the best exponent | `exists_not_similar_of_lt_gammaExp` | proved |
| The same criterion for identification up to similarity | `identifiesSimAt_gammaExp_iff`, `isLeast_gammaExp_sim` | proved, not compared |
| Records with missing and false entries: counting | `WidthReadings.robust_iff`, `robust_bodies` | proved, not compared |
| One configuration all of whose sub-configurations are badly approximable | `exists_all_bad`, `exists_all_badlyApproximable` | proved, not compared |
| Criterion, one configuration, best exponent and failure with missing and false readings | `robustAt_gammaExp_iff`, `exists_robust_all`, `not_robust_of_lt_gammaExp`, `not_robust_of_le_one` | proved |
| The criterion over all exponents from the threshold as an assumption | `identifiesAt_gammaExp_iff_of_local`, `not_determines_of_lt_gammaExp_of_local` | conditional, not a main theorem |
| Number of common correct readings when readings have errors | `WidthReadings.common_good` | proved, not compared |
| Errors in the chord measure or in the widths | none | not formalized |
| One observation chosen for each exponent does not suffice | none | not formalized |
| Bodies with the same chord measure as the disc | none | not formalized |
| Values of the constants; dimensions three and higher | none | not claimed |
