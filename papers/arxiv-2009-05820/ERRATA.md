# Corrections to Empty axis-parallel boxes

The references use the page numbers of arXiv v3. The published edition uses the same statement numbers. [Preprint](https://arxiv.org/abs/2009.05820v3) · [Journal edition](https://doi.org/10.1093/imrn/rnab123)

## Claim 3 and Definition 7

Claim 3 quantifies over all integer progression multipliers. Restrict it to $k\ge0$, the multipliers used to generate the radical-inverse point indices. In Definition 7 allow $A'=D'$ alongside $A'<D'$. The count of possible representatives in Claim 9 still satisfies $\gamma^{28}$. [Claim 3](https://arxiv.org/pdf/2009.05820v3#page=7) · [Definition 7](https://arxiv.org/pdf/2009.05820v3#page=10) · [claim3](EmptyBoxes/Rounding.lean#L37) · [claim9](EmptyBoxes/Representatives.lean#L40)

For the original three bases $7,11,13$, take $\gamma=1001$, $n=\gamma^{11}(\gamma^9-1)$, and the topmost canonical cell at level 17 in each coordinate. Its progression starts at $A=D-1$ with $D=\gamma^{17}$. A single three-digit subcell per coordinate gives a good pair. Rounding the coefficients yields equal physical values $D-\gamma^8$. At $x=0$ and $k=-1$, the rounded progression reaches zero and the true index is $-1$. [equal_rounded_endpoints](EmptyBoxes/RoundingBoundary.lean#L44) · [PrintedTransfer](EmptyBoxes/RoundingBoundary.lean#L71) · [not_printedTransfer](EmptyBoxes/RoundingBoundary.lean#L84)

## Claim 8 and the choice of primes

In dimension three the printed list starts with $p=7$. For the interval $[1/7,1/7+1/49)$, both shift indices $r=0$ and $r=3$ give a bad interval. Each interval meets a coarse grid endpoint and has length below $2/49$. Thus the at-most-one-bad-shift statement fails for that list. [Claim 8](https://arxiv.org/pdf/2009.05820v3#page=9) · [claim8_seven_counterexample](EmptyBoxes/BadShifts.lean#L86) · [PrintedShiftSeparation](EmptyBoxes/SourceStatements.lean#L10) · [not_printedShiftSeparation](EmptyBoxes/SourceStatements.lean#L16)

Use $11,13,17$ when $d=3$. The original list works for $d\ge4$. With $p>2d+1$, Claim 8 supplies the separated shifts used in Theorem 2, while the cubic base bound and all the stated volume constants still hold. [basePrime](EmptyBoxes/PrimeBases.lean#L63) · [basePrime_large](EmptyBoxes/PrimeBases.lean#L87) · [basePrime_le_cube](EmptyBoxes/PrimeBases.lean#L97) · [claim8](EmptyBoxes/BadShifts.lean#L64) · [theorem2](EmptyBoxes/UpperTheorem.lean#L18)

## Proposition 8

Add the hypothesis $d\ge2$. In one dimension the largest guaranteed empty arc for an optimal $n$-point set has length $1/n$, whereas $\log 1=0$ makes the printed upper bound zero. Taking $n=2$ gives a counterexample using proper arcs. [Proposition 8](https://arxiv.org/pdf/2009.05820v3#page=12) · [circle_gap](EmptyBoxes/TorusGap.lean#L9) · [torus_dimension_one](EmptyBoxes/TorusGap.lean#L71) · [PrintedTorusBound](EmptyBoxes/SourceStatements.lean#L28) · [not_printedTorusBound](EmptyBoxes/SourceStatements.lean#L32)

The argument using Theorem 2 at $n/d$ applies for $d\ge3$. For $d=2$, project a three-dimensional configuration into the plane. Cutting both circular intervals retains an ordinary rectangle of at least one fourth of the toroidal area. The constants suffice because $9\log 3<2e^2\log 2$. [torus_projection](EmptyBoxes/TorusConstruction.lean#L51) · [proposition8](EmptyBoxes/TorusBound.lean#L51)

## Minor textual corrections

- **Theorem 3, p. 2.** Use $R_0$ for the parameter denoted by $R$ in the opening phrase. The displayed hypotheses and bound use $R_0$. [Theorem 3](https://arxiv.org/pdf/2009.05820v3#page=2)
- **Simple weight, p. 4.** With $R_0=2d$, the scale condition is $2d\le n$. The complementary small-budget range is where the right-hand side of Theorem 1 is nonpositive. [Proof of Theorem 1](https://arxiv.org/pdf/2009.05820v3#page=4) · [theorem1](EmptyBoxes/LowerTheorems.lean#L12)
- **Definition 6 and endpoint encoding, pp. 6 and 10.** A half-open fine-grid interval may have upper endpoint $p_i^3$. Keep that exclusive endpoint distinct from the ordinary index zero. Its initial residue and positive length encode the interval, including the full-width case, within the stated descriptor count. [Definition 6](https://arxiv.org/pdf/2009.05820v3#page=10) · [descriptor_spec](EmptyBoxes/Descriptors.lean#L80) · [descriptor_card](EmptyBoxes/Descriptors.lean#L50)
- **Proof of Claim 7, p. 9.** An interval of mesh $p_i^{-\ell_i}$ inside a level-$k_i$ canonical cell has endpoint offsets bounded above by $p_i^{\ell_i-k_i}$, including the exclusive endpoint. The printed exponent has its two indices reversed. [Claim 7 proof](https://arxiv.org/pdf/2009.05820v3#page=9) · [good_coordinate](EmptyBoxes/GoodCoordinates.lean#L21) · [claim7](EmptyBoxes/ShrunkBox.lean#L42)
