module

public import Mathlib

@[expose] public section

/-!
# Trigonometric identities for the third order term at the disc

With `C = cos (s/2)`, `S = sin (s/2)`, `k = cos (j s)`, `l = sin (j s)`, `c = cos (j x)`,
`d = sin (j x)` the third order term of the density of a disc perturbed in degree `j` is a
combination of nine products, each a cubic form in `(c, d)`. The coefficient of `cos (j x)` of each
product is reduced to `cos (n s)`, `cos s cos (n s)`, `sin s sin (n s)`, `cos² s cos (n s)`,
`cos s sin s sin (n s)` with `n = 0, j, 2j`.
-/

namespace FixedWidths.Cub

section
variable (j C S k l c d : ℝ)

/-- `cos (j (x + s))`. -/
noncomputable def U : ℝ := c * k - d * l
/-- The first component of the variation of the chord, in the rotated frame. -/
noncomputable def X : ℝ := ((U k l c d + c) * C + j * ((d * k + c * l) - d) * S) / 2
/-- The second component. -/
noncomputable def Y : ℝ := ((c - U k l c d) * S + j * ((d * k + c * l) + d) * C) / 2
/-- The squared length of the variation. -/
noncomputable def N2 : ℝ := X j C S k l c d ^ 2 + Y j C S k l c d ^ 2
/-- The variation of the distance. -/
noncomputable def Be : ℝ := 2 * (C * X j C S k l c d - S * Y j C S k l c d)

/-- A product of third order. -/
noncomputable def P1 : ℝ := X j C S k l c d * N2 j C S k l c d * C
/-- A product of third order. -/
noncomputable def P2 : ℝ := X j C S k l c d ^ 3 * C
/-- A product of third order. -/
noncomputable def P3 : ℝ := N2 j C S k l c d * Be j C S k l c d
/-- A product of third order. -/
noncomputable def P4 : ℝ := N2 j C S k l c d * C ^ 2 * (U k l c d + c)
/-- A product of third order. -/
noncomputable def P5 : ℝ := X j C S k l c d ^ 2 * Be j C S k l c d
/-- A product of third order. -/
noncomputable def P6 : ℝ := X j C S k l c d ^ 2 * C ^ 2 * (U k l c d + c)
/-- A product of third order. -/
noncomputable def P7 : ℝ := C * X j C S k l c d * Be j C S k l c d * (U k l c d + c)
/-- A product of third order. -/
noncomputable def P8 : ℝ := C ^ 3 * X j C S k l c d * U k l c d * c
/-- A product of third order. -/
noncomputable def P9 : ℝ := C ^ 2 * Be j C S k l c d * U k l c d * c
end

/-- The coefficient of `cos (j x)` of a cubic form in `(cos (j x), sin (j x))`. -/
noncomputable def av (P : ℝ → ℝ → ℝ) : ℝ := (2 * P 1 0 + (P 1 1 + P 1 (-1)) / 2) / 4

/-- `P` is a cubic form. -/
def Hom3 (P : ℝ → ℝ → ℝ) : Prop := ∀ c d, P c d = P 1 0 * c ^ 3 +
  ((P 1 1 - P 1 (-1)) / 2 - P 0 1) * (c ^ 2 * d) + ((P 1 1 + P 1 (-1)) / 2 - P 1 0) * (c * d ^ 2) +
  P 0 1 * d ^ 3

variable (j C S k l : ℝ)

lemma hom_P1 : Hom3 (P1 j C S k l) := fun c d => by
  simp only [P1, Be, N2, X, Y, U]; ring
lemma hom_P2 : Hom3 (P2 j C S k l) := fun c d => by
  simp only [P2, Be, N2, X, Y, U]; ring
lemma hom_P3 : Hom3 (P3 j C S k l) := fun c d => by
  simp only [P3, Be, N2, X, Y, U]; ring
lemma hom_P4 : Hom3 (P4 j C S k l) := fun c d => by
  simp only [P4, Be, N2, X, Y, U]; ring
lemma hom_P5 : Hom3 (P5 j C S k l) := fun c d => by
  simp only [P5, Be, N2, X, Y, U]; ring
lemma hom_P6 : Hom3 (P6 j C S k l) := fun c d => by
  simp only [P6, Be, N2, X, Y, U]; ring
lemma hom_P7 : Hom3 (P7 j C S k l) := fun c d => by
  simp only [P7, Be, N2, X, Y, U]; ring
lemma hom_P8 : Hom3 (P8 j C S k l) := fun c d => by
  simp only [P8, Be, N2, X, Y, U]; ring
lemma hom_P9 : Hom3 (P9 j C S k l) := fun c d => by
  simp only [P9, Be, N2, X, Y, U]; ring

variable {k l C S}

lemma av_P1 (h1 : k ^ 2 + l ^ 2 = 1) (h2 : C ^ 2 + S ^ 2 = 1) :
    av (P1 j C S k l) = ((7*j^2 + 5)/64) + (3*(j^2 + 3)/64 * ((C ^ 2 - S ^ 2))) + (-(j - 1)*(j + 1)/16 * ((C ^
      2 - S ^ 2) ^ 2)) + ((j^2 + 3)/32 * (k)) + ((j^2 + 3)/16 * ((C ^ 2 - S ^ 2) * k)) +
      (j*(j^2 + 3)/16 * (2 * S * C * l)) + ((j^2 + 3)/32 * ((C ^ 2 - S ^ 2) ^ 2 * k)) +
      (-j*(j^2 - 5)/32 * ((C ^ 2 - S ^ 2) * (2 * S * C) * l)) + (-(5*j^2 - 1)/64 * ((k ^ 2 -
      l ^ 2))) + ((j^2 + 3)/64 * ((C ^ 2 - S ^ 2) * (k ^ 2 - l ^ 2))) + (-j*(j^2 - 5)/64 *
      (2 * S * C * (2 * k * l))) + ((3*j^2 + 1)/32 * ((C ^ 2 - S ^ 2) ^ 2 * (k ^ 2 - l ^
      2))) + (j*(j^2 + 3)/32 * ((C ^ 2 - S ^ 2) * (2 * S * C) * (2 * k * l))) := by
  simp only [av, P1, Be, N2, X, Y, U]
  linear_combination (C^4*k*(j^2/32 + 3/32) + C^4*(j^2/8 + 1/8) + C^3*S*l*(3*j^3/32 + j/32) +
    C^2*S^2*k*(j^2/32 + 3/32) + C^2*S^2*(15*j^2/32 - 3/32) + C^2*(j^2/64 + 3/64) +
    C*S^3*l*(3*j^3/32 + j/32) + S^4*(3*j^2/32 + 1/32) + S^2*(-j^2/64 - 3/64) - 5*j^2/64 +
    1/64) * h1 +
    (C^2*k^2*(1/8 - j^2/8) + C^2*k*(3*j^2/32 + 9/32) + C^2*(7*j^2/32 + 5/32) +
    C*S*k*l*(-j^3/16 + 5*j/16) + C*S*l*(j^3/8 + 3*j/8) + S^2*k^2*(-3*j^2/16 - 1/16) +
    S^2*k*(-j^2/32 - 3/32) + S^2*(5*j^2/32 - 1/32) + 3*j^2/16 + k^2*(1/32 - 5*j^2/32) +
    k*(j^2/32 + 3/32) + 1/16) * h2

lemma av_P2 (h1 : k ^ 2 + l ^ 2 = 1) (h2 : C ^ 2 + S ^ 2 = 1) :
    av (P2 j C S k l) = (9*(j^2 + 1)/128) + (9/64 * ((C ^ 2 - S ^ 2))) + (-9*(j - 1)*(j + 1)/128 * ((C ^ 2 - S
      ^ 2) ^ 2)) + (3/32 * (k)) + (3/16 * ((C ^ 2 - S ^ 2) * k)) + (3*j*(j^2 + 3)/64 * (2 *
      S * C * l)) + (3/32 * ((C ^ 2 - S ^ 2) ^ 2 * k)) + (-3*j*(j^2 - 3)/64 * ((C ^ 2 - S ^
      2) * (2 * S * C) * l)) + (-3*(3*j^2 - 1)/128 * ((k ^ 2 - l ^ 2))) + (3/64 * ((C ^ 2 -
      S ^ 2) * (k ^ 2 - l ^ 2))) + (-3*j*(j^2 - 3)/128 * (2 * S * C * (2 * k * l))) +
      (3*(3*j^2 + 1)/128 * ((C ^ 2 - S ^ 2) ^ 2 * (k ^ 2 - l ^ 2))) + (3*j*(j^2 + 3)/128 *
      ((C ^ 2 - S ^ 2) * (2 * S * C) * (2 * k * l))) := by
  simp only [av, P2, Be, N2, X, Y, U]
  linear_combination (3*C^4*k/32 + C^4*(9*j^2/128 + 15/128) + 3*C^3*S*j*l/32 + 3*C^2*S^2*j^2*k/32 +
    C^2*S^2*(21*j^2/64 - 3/64) + 3*C^2/64 + 3*C*S^3*j^3*l/32 + S^4*(9*j^2/128 + 3/128) -
    3*S^2/64 - 9*j^2/128 + 3/128) * h1 +
    (C^2*k^2*(9/64 - 9*j^2/64) + 9*C^2*k/32 + C^2*(9*j^2/64 + 9/64) + C*S*k*l*(-3*j^3/32 +
    9*j/32) + C*S*l*(3*j^3/32 + 9*j/32) + S^2*k^2*(-9*j^2/64 - 3/64) - 3*S^2*k/32 +
    S^2*(9*j^2/64 - 3/64) + 9*j^2/64 + k^2*(3/64 - 9*j^2/64) + 3*k/32 + 3/64) * h2

lemma av_P3 (h1 : k ^ 2 + l ^ 2 = 1) (h2 : C ^ 2 + S ^ 2 = 1) :
    av (P3 j C S k l) = (3*(j^2 + 3)/16 * ((C ^ 2 - S ^ 2))) + ((j^2 + 3)/8 * (k)) + ((j^2 + 3)/8 * ((C ^ 2 -
      S ^ 2) ^ 2 * k)) + (-j*(j^2 - 5)/8 * ((C ^ 2 - S ^ 2) * (2 * S * C) * l)) + ((j^2 +
      3)/16 * ((C ^ 2 - S ^ 2) * (k ^ 2 - l ^ 2))) + (-j*(j^2 - 5)/16 * (2 * S * C * (2 * k
      * l))) := by
  simp only [av, P3, Be, N2, X, Y, U]
  linear_combination (C^4*k*(j^2/16 + 3/16) + C^4*(j^2/16 + 3/16) + C^2*S^2*k*(j^2/8 + 3/8) + C^2*(j^2/16 +
    3/16) + S^4*k*(j^2/16 + 3/16) + S^4*(-j^2/16 - 3/16) + S^2*(-j^2/16 - 3/16)) * h1 +
    (C^2*k^2*(j^2/8 + 3/8) + C^2*k*(j^2/8 + 3/8) + C^2*(j^2/8 + 3/8) + C*S*k*l*(-j^3/4 +
    5*j/4) + S^2*k^2*(-j^2/8 - 3/8) + S^2*k*(j^2/8 + 3/8) + S^2*(-j^2/8 - 3/8) + k*(j^2/8 +
    3/8)) * h2

lemma av_P4 (h1 : k ^ 2 + l ^ 2 = 1) (h2 : C ^ 2 + S ^ 2 = 1) :
    av (P4 j C S k l) = ((3*j^2 + 5)/32) + (3*(j^2 + 3)/32 * ((C ^ 2 - S ^ 2))) + (1/8 * ((C ^ 2 - S ^ 2) ^
      2)) + ((j^2 + 3)/16 * (k)) + ((j^2 + 3)/8 * ((C ^ 2 - S ^ 2) * k)) + (j/4 * (2 * S * C
      * l)) + ((j^2 + 3)/16 * ((C ^ 2 - S ^ 2) ^ 2 * k)) + (j/4 * ((C ^ 2 - S ^ 2) * (2 * S
      * C) * l)) + (-(j - 1)*(j + 1)/32 * ((k ^ 2 - l ^ 2))) + ((j^2 + 3)/32 * ((C ^ 2 - S ^
      2) * (k ^ 2 - l ^ 2))) + (j/8 * (2 * S * C * (2 * k * l))) + ((j^2 + 1)/16 * ((C ^ 2 -
      S ^ 2) ^ 2 * (k ^ 2 - l ^ 2))) + (j/8 * ((C ^ 2 - S ^ 2) * (2 * S * C) * (2 * k * l))) := by
  simp only [av, P4, Be, N2, X, Y, U]
  linear_combination (C^4*k*(j^2/16 + 3/16) + C^4*(j^2/8 + 1/4) + C^2*S^2*k*(j^2/16 + 3/16) +
    C^2*S^2*(3*j^2/16 - 3/16) + C^2*(j^2/32 + 3/32) + S^4*(j^2/16 + 1/16) + S^2*(-j^2/32 -
    3/32) - j^2/32 + 1/32) * h1 +
    (C^2*k^2/4 + C^2*k*(3*j^2/16 + 9/16) + C^2*(3*j^2/16 + 5/16) + C*S*j*k*l/2 + C*S*j*l/2 +
    S^2*k^2*(-j^2/8 - 1/8) + S^2*k*(-j^2/16 - 3/16) + S^2*(j^2/16 - 1/16) + j^2/8 +
    k^2*(1/16 - j^2/16) + k*(j^2/16 + 3/16) + 1/8) * h2

lemma av_P5 (h1 : k ^ 2 + l ^ 2 = 1) (h2 : C ^ 2 + S ^ 2 = 1) :
    av (P5 j C S k l) = ((j^2 + 2)/16) + (3*(j^2 + 3)/32 * ((C ^ 2 - S ^ 2))) + (-5*(j - 1)*(j + 1)/32 * ((C ^
      2 - S ^ 2) ^ 2)) + ((j^2 + 3)/16 * (k)) + (-(j^2 - 3)/8 * ((C ^ 2 - S ^ 2) * k)) +
      (j*(j^2 + 3)/16 * (2 * S * C * l)) + ((j^2 + 3)/16 * ((C ^ 2 - S ^ 2) ^ 2 * k)) +
      (-j*(j^2 - 5)/16 * ((C ^ 2 - S ^ 2) * (2 * S * C) * l)) + (-(2*j^2 - 1)/16 * ((k ^ 2 -
      l ^ 2))) + ((j^2 + 3)/32 * ((C ^ 2 - S ^ 2) * (k ^ 2 - l ^ 2))) + (-j*(j^2 - 5)/32 *
      (2 * S * C * (2 * k * l))) + ((3*j^2 + 1)/32 * ((C ^ 2 - S ^ 2) ^ 2 * (k ^ 2 - l ^
      2))) + (j*(j^2 + 3)/32 * ((C ^ 2 - S ^ 2) * (2 * S * C) * (2 * k * l))) := by
  simp only [av, P5, Be, N2, X, Y, U]
  linear_combination (3*C^4*k/16 + C^4*(3*j^2/32 + 7/32) + C^3*S*j*l/8 + 3*C^2*S^2*j^2/8 + C^2*S^2*k*(j^2/16 +
    3/16) + C^2*(j^2/32 + 3/32) + C*S^3*j*l/8 + S^4*j^2*k/16 + S^4*(j^2/32 + 1/32) +
    S^2*(-j^2/32 - 3/32) - j^2/8 + 1/16) * h1 +
    (C^2*k^2*(5/16 - 3*j^2/16) + C^2*k*(9/16 - j^2/16) + C^2*(j^2/4 + 1/4) + C*S*k*l*(-j^3/8
    + 5*j/8) + C*S*l*(j^3/8 + 3*j/8) + S^2*k^2*(-5*j^2/16 - 1/16) + S^2*k*(3*j^2/16 - 3/16)
    + S^2*(j^2/8 - 1/8) + 3*j^2/16 + k^2*(1/8 - j^2/4) + k*(j^2/16 + 3/16) + 1/16) * h2

lemma av_P6 (h1 : k ^ 2 + l ^ 2 = 1) (h2 : C ^ 2 + S ^ 2 = 1) :
    av (P6 j C S k l) = (3*(j^2 + 3)/64) + (9/32 * ((C ^ 2 - S ^ 2))) + (-3*(j^2 - 3)/64 * ((C ^ 2 - S ^ 2) ^
      2)) + (3/16 * (k)) + (3/8 * ((C ^ 2 - S ^ 2) * k)) + (3*j/16 * (2 * S * C * l)) +
      (3/16 * ((C ^ 2 - S ^ 2) ^ 2 * k)) + (3*j/16 * ((C ^ 2 - S ^ 2) * (2 * S * C) * l)) +
      (-3*(j - 1)*(j + 1)/64 * ((k ^ 2 - l ^ 2))) + (3/32 * ((C ^ 2 - S ^ 2) * (k ^ 2 - l ^
      2))) + (3*j/32 * (2 * S * C * (2 * k * l))) + (3*(j^2 + 1)/64 * ((C ^ 2 - S ^ 2) ^ 2 *
      (k ^ 2 - l ^ 2))) + (3*j/32 * ((C ^ 2 - S ^ 2) * (2 * S * C) * (2 * k * l))) := by
  simp only [av, P6, Be, N2, X, Y, U]
  linear_combination (3*C^4*k/16 + C^4*(3*j^2/64 + 15/64) + C^3*S*j*l/8 + C^2*S^2*j^2*k/16 + C^2*S^2*(7*j^2/32
    - 3/32) + 3*C^2/32 + S^4*(3*j^2/64 + 3/64) - 3*S^2/32 - 3*j^2/64 + 3/64) * h1 +
    (C^2*k^2*(9/32 - 3*j^2/32) + 9*C^2*k/16 + C^2*(3*j^2/32 + 9/32) + 3*C*S*j*k*l/8 +
    3*C*S*j*l/8 + S^2*k^2*(-3*j^2/32 - 3/32) - 3*S^2*k/16 + S^2*(3*j^2/32 - 3/32) + 3*j^2/32
    + k^2*(3/32 - 3*j^2/32) + 3*k/16 + 3/32) * h2

lemma av_P7 (h1 : k ^ 2 + l ^ 2 = 1) (h2 : C ^ 2 + S ^ 2 = 1) :
    av (P7 j C S k l) = ((j^2 + 4)/16) + (9/16 * ((C ^ 2 - S ^ 2))) + (-(j^2 - 5)/16 * ((C ^ 2 - S ^ 2) ^ 2))
      + (3/8 * (k)) + (3/4 * ((C ^ 2 - S ^ 2) * k)) + (j/4 * (2 * S * C * l)) + (3/8 * ((C ^
      2 - S ^ 2) ^ 2 * k)) + (3*j/8 * ((C ^ 2 - S ^ 2) * (2 * S * C) * l)) + (-(j^2 - 2)/16
      * ((k ^ 2 - l ^ 2))) + (3/16 * ((C ^ 2 - S ^ 2) * (k ^ 2 - l ^ 2))) + (3*j/16 * (2 * S
      * C * (2 * k * l))) + ((j^2 + 1)/16 * ((C ^ 2 - S ^ 2) ^ 2 * (k ^ 2 - l ^ 2))) + (j/8
      * ((C ^ 2 - S ^ 2) * (2 * S * C) * (2 * k * l))) := by
  simp only [av, P7, Be, N2, X, Y, U]
  linear_combination (3*C^4*k/8 + C^4*(j^2/16 + 7/16) + C^3*S*j*l/8 + C^2*S^2*j^2/8 + 3*C^2*S^2*k/8 + 3*C^2/16
    + C*S^3*j*l/8 + S^4*(j^2/16 + 1/16) - 3*S^2/16 - j^2/16 + 1/8) * h1 +
    (C^2*k^2*(5/8 - j^2/8) + 9*C^2*k/8 + C^2*(j^2/8 + 1/2) + 3*C*S*j*k*l/4 + C*S*j*l/2 +
    S^2*k^2*(-j^2/8 - 1/8) - 3*S^2*k/8 + S^2*(j^2/8 - 1/4) + j^2/8 + k^2*(1/4 - j^2/8) +
    3*k/8 + 1/8) * h2

lemma av_P8 (h1 : k ^ 2 + l ^ 2 = 1) (h2 : C ^ 2 + S ^ 2 = 1) :
    av (P8 j C S k l) = (1/16) + (1/8 * ((C ^ 2 - S ^ 2))) + (1/16 * ((C ^ 2 - S ^ 2) ^ 2)) + (3/32 * (k)) +
      (3/16 * ((C ^ 2 - S ^ 2) * k)) + (j/32 * (2 * S * C * l)) + (3/32 * ((C ^ 2 - S ^ 2) ^
      2 * k)) + (j/32 * ((C ^ 2 - S ^ 2) * (2 * S * C) * l)) + (1/32 * ((k ^ 2 - l ^ 2))) +
      (1/16 * ((C ^ 2 - S ^ 2) * (k ^ 2 - l ^ 2))) + (j/32 * (2 * S * C * (2 * k * l))) +
      (1/32 * ((C ^ 2 - S ^ 2) ^ 2 * (k ^ 2 - l ^ 2))) + (j/32 * ((C ^ 2 - S ^ 2) * (2 * S *
      C) * (2 * k * l))) := by
  simp only [av, P8, Be, N2, X, Y, U]
  linear_combination (5*C^4/32 - C^2*S^2/16 + C^2/16 + S^4/32 - S^2/16 + 1/32) * h1 +
    (3*C^2*k^2/16 + 9*C^2*k/32 + 3*C^2/32 + C*S*j*k*l/8 + C*S*j*l/16 - S^2*k^2/16 -
    3*S^2*k/32 - S^2/32 + k^2/16 + 3*k/32 + 1/32) * h2

lemma av_P9 (h1 : k ^ 2 + l ^ 2 = 1) (h2 : C ^ 2 + S ^ 2 = 1) :
    av (P9 j C S k l) = (1/4) + (1/4 * ((C ^ 2 - S ^ 2))) + (3/8 * ((C ^ 2 - S ^ 2) * k)) + (j/8 * (2 * S * C
      * l)) + (3/8 * ((C ^ 2 - S ^ 2) ^ 2 * k)) + (j/8 * ((C ^ 2 - S ^ 2) * (2 * S * C) *
      l)) + (1/8 * ((k ^ 2 - l ^ 2))) + (1/8 * ((C ^ 2 - S ^ 2) * (k ^ 2 - l ^ 2))) := by
  simp only [av, P9, Be, N2, X, Y, U]
  linear_combination (C^4/4 + C^2*S^2/4 + C^2/8 - S^2/8 + 1/8) * h1 +
    (C^2*k^2/2 + 3*C^2*k/8 + C^2/4 + C*S*j*l/4 - 3*S^2*k/8 + k^2/4 + 1/8) * h2

end FixedWidths.Cub
