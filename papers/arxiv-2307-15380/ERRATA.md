# Errata for *Tight Bound and Structural Theorem for Joints*

The numbering follows [arXiv v3](https://arxiv.org/abs/2307.15380v3).

## Lemmas 3.7 and 5.4 — signed point bounds in the derivative tests

Keep the priority timestamp $T_{\vec z}$ of Definition 3.4. Let $v_q(t)$ count the visits completed at $q$ by time $t$. Just before the visit of order $k=|\alpha|$ at $p$, use the following lower bound at $q$ in the sum defining the derivative test.

$$
\widetilde v_q(p,k)=n+(k-n)\frac{z_q}{z_p}.
$$

This number may be negative. Every nonnegative integer $j<\widetilde v_q(p,k)$ satisfies $(j-n)/z_q<(k-n)/z_p$, so its visit at $q$ has already occurred. In particular, $\widetilde v_q(p,k)\le v_q(T_{\vec z}(p,k)-1)$ for every way of ordering ties. Using the signed value can only add derivative conditions. The induction in Lemma 3.5 therefore still gives the point multiplicity bound $v_p(t_f)$. Keep the original stopping rule $T_{\vec z}(p,k)\le t_f$, equivalently $k<v_p(t_f)$. [Definition 3.4 and Lemma 3.5, p. 13](https://arxiv.org/pdf/2307.15380v3#page=13) · [Lean inclusion for lines](TightJoints/SignedOrders.lean)

The same prescription covers lines and curves. Let $\ell$ be the $i$-th chosen line or curve at $p$, let $s$ count its marked points, and put $D=1$ for a line or $D=\deg\ell$ for a curve. Retain the derivative condition at $\alpha$ when every chosen $\ell$ satisfies

$$
\sum_{q\text{ marked on }\ell}\widetilde v_q(p,k)
\ \le\ Dn+(s-D)(k-\alpha_i).
$$

For $n>0$, put $a=\alpha/n$. Substituting the signed value gives exactly

$$
a_i+\beta_{p,i}(|a|-a_i)\le\beta_{p,i},
\qquad
\beta_{p,i}=1-\frac{(s-D)z_p}{\sum_{q\text{ marked on }\ell}z_q}.
$$

Thus the paper's polytope gives the limiting volume of the **modified** derivative tests. At a cutoff with $v_p(t_f)/n\to r_p$, the condition $|\alpha|<v_p(t_f)$ tends to the cutoff $|a|\le r_p$. In positive dimension the boundary hyperplanes have zero ambient volume, including at $r_p=0$. At full time $v_p(t_f)=n+1$ and $r_p=1$. This restores the volume equalities in Lemmas 3.7 and 5.4 and gives the volume bounds in Corollaries 3.8 and 5.5 by the same dimension counts as in the paper. [Lemma 3.7, pp. 14–15](https://arxiv.org/pdf/2307.15380v3#page=14) · [Lemma 5.4, p. 29](https://arxiv.org/pdf/2307.15380v3#page=29) · [Lean line inequalities](TightJoints/SignedOrders.lean) · [Lean curve inequalities](TightJoints/Curves/SignedOrders.lean) · [Vanishing and dimension counts](TightJoints/SignedConsequences.lean) · [Line volume limit](TightJoints/SignedVolume.lean) · [Curve volume limit](TightJoints/Curves/SignedVolume.lean)

For the original tests, the normalized count of earlier visits approximates the **positive part** of the displayed affine expression, with error at most $1/n$. On the four-by-two grid, the original tests at the chosen joint are empty at a cutoff where the printed polytope has area $1/200$. Even after all visits are complete, any limit of the full sequence of normalized counts is at least $1/200$ below the printed volume. This same grid consists of degree-one curves, so it also tests the full-time assertion in Lemma 5.4. [Visit count](TightJoints/ClippedVisits.lean) · [Full-time gap](TightJoints/GridFailure.lean#L80) · [Curve counterexample](TightJoints/Curves/Grid.lean#L67)

The original tests still give the upper estimate used in the proofs of Theorems 1.2 and 1.4. Section 4 treats the tight case using equal weights. Then $\widetilde v_q(p,k)=k$ and the earlier visit counts differ from it by at most one. [Section 4, p. 23](https://arxiv.org/pdf/2307.15380v3#page=23) · [Corrected line limit](TightJoints/SignedVolume.lean#L129) · [Corrected full-time curve limit](TightJoints/Curves/SignedVolume.lean#L29)

## Lemmas 3.3, 5.1 and 5.2 — division by the number of marks minus the degree

For a curve with $s$ marked points and degree $D$, the quotient in Lemma 5.1 gives the stated lower bound when $s>D$. At $s=D$ the denominator vanishes. At $s<D$ dividing reverses the inequality. For example, with one marked point on a parabola, $f=1$, $n=1$ and prescribed multiplicity zero, the quotient is $2$ and the actual multiplicity is zero. Changing the point bounds in a weighted timestamp cannot repair this example because Lemma 5.1 has no timestamp. Lemma 3.3 has the same zero denominator on a line with one marked point. [Lemma 3.3, p. 12](https://arxiv.org/pdf/2307.15380v3#page=12) · [Lemma 5.1, p. 28](https://arxiv.org/pdf/2307.15380v3#page=28) · [Lean counterexample](TightJoints/Curves/DividedBound.lean)

Use the Bézout inequality before division. For any derivative index $\gamma$ of order $h=|\gamma|$, if $\sum_q r_q>Dn+(s-D)h$, then $H^\gamma f$ vanishes on the curve. This supplies the curve conclusion of Lemma 5.2 at every stopping time. In the signed test above, when $s\le D$ each $\widetilde v_q(p,k)\le n$ and $0\le k-\alpha_i\le n$, so the test inequality holds automatically. In particular the same formula handles a one-point line. [Undivided Bézout proof](TightJoints/Curves/Intersection.lean) · [Lemma 5.2](TightJoints/Curves/Vanishing.lean) · [Line version](TightJoints/LineStages.lean)

## Lemma 5.7 — restricting the set of marked points

The proof uses $s-D\ge0$ after restricting to fewer marked points. The hypothesis gives this inequality for the full set of marks. A restriction can leave fewer than $D$ marks on a curve. On each restriction, charge the curve $\min(s,D)$, where $s$ now counts its remaining marks. If $s<D$, a tangent line at each remaining marked point preserves the required tangent directions with total degree at most $s$. The balancing argument then uses nonnegative coefficients on every restriction. This issue concerns how many points remain on a curve, independently of their visit order. [Proof of Lemma 5.7, p. 30](https://arxiv.org/pdf/2307.15380v3#page=30) · [Tangent-line replacement and Lemma 5.7](TightJoints/Curves/GeometricBalance.lean) · [Capped-degree balancing](TightJoints/Curves/CostBalance.lean) · [Theorem 1.4](TightJoints/Curves/Main.lean)

## Other corrections

- **Lemma 3.11.** In the average incidence score, count the lines selected at least once among the marked directions. Section 2.1 fixes these directions separately at each joint. For a single plane joint formed by three concurrent lines, only two lines are selected. Its score is zero, whereas counting all three gives $2-3=-1$. Discarding unused lines gives the stated balancing formula and suffices for Theorem 1.2. [Paper, pp. 15–16](https://arxiv.org/pdf/2307.15380v3#page=15) · [Marked-line balancing](TightJoints/MarkedBalancing.lean)
- **Example 1.1.** The description of all geometric joints of the arrangement holds for $d\ge2$. In dimension one the intersection of zero hyperplanes is the whole affine line. Every point on it is a joint, and the selected hyperplanes can mark only some of those points. [Paper, p. 1](https://arxiv.org/pdf/2307.15380v3#page=1) · [Lean proof](TightJoints/Structural/GenericJoints.lean)
- **Theorem 1.7.** The lower bound holds for $0\le k\le r$. Its equality characterization requires $k<r$. For $k=r$ the empty facet family already meets the requirement for every top family. [Paper, p. 5](https://arxiv.org/pdf/2307.15380v3#page=5) · [Lean counterexample](TightJoints/SetTheory/PrintedStatements.lean)
- **Definition 2.10 and Proposition 2.13.** Require the pure directional operator applied to a polynomial in the curve ideal to vanish **at the marked point**. On the rational parabola $y=x^2$ at the origin, the horizontal derivative of $y-x^2$ restricts to $-2x$. A constant multiple of the defining equation cannot cancel it along the curve. Pointwise vanishing suffices in Proposition 2.13. [Paper, pp. 8–9](https://arxiv.org/pdf/2307.15380v3#page=8) · [Cited construction, Section 4](https://arxiv.org/html/2008.01610#S4) · [Parabola](TightJoints/Curves/Parabola.lean) · [Pointwise proof](TightJoints/Curves/MixedJet.lean)
- **Claim 3.12.** On the positive branch of the excluded area, the denominator in the second derivative is $(1-\beta)^3$. Its numerator $(r+\gamma-1)^2$ can vanish. Convexity suffices at that step. [Paper, p. 17](https://arxiv.org/pdf/2307.15380v3#page=17) · [Section-area proof](https://github.com/william851119/formalized-papers/blob/1a3dc1ed2635ced691d2a78a68e02e460e6cddec/papers/arxiv-2307-15379/KKEntropy/Joints/PolytopeSection.lean)
- **Lemma 4.5.** Use the polynomial multiplicity estimate for $M>d$. At $M=d$ there is a single joint, and the structural conclusion follows directly. [Paper, p. 24](https://arxiv.org/pdf/2307.15380v3#page=24) · [Boundary case](TightJoints/Structural/Singleton.lean)
- **Example 4.9.** The third coordinate of the common ruling is $t(c_i y_{ij}+d_i)$, so its direction has third coordinate $c_i y_{ij}+d_i$. [Paper, p. 27](https://arxiv.org/pdf/2307.15380v3#page=27) · [Ruling equations](TightJoints/Structural/RegulusGeometry.lean)
- **Corollary 6.8.** Divide each variety's marked incidence count by its degree when forming the importance at a joint. This cancels the degree factor in Corollary 6.7. The printed importance works for degree-one varieties. The line $y=x$ and cubic $y=x^3$ give average importance $9$ against the printed upper bound $6$. [Paper, pp. 37–38](https://arxiv.org/pdf/2307.15380v3#page=37) · [Counterexample](TightJoints/Varieties/IncidenceCounterexample.lean) · [Corrected proof](TightJoints/Varieties/ImportanceMain.lean)
- **Definition 7.2 and Question 7.3.** Require each projected face used at a marked set to be contained in that set. In Question 7.3 take the minimum over projections when formulating the proposed geometric minimum. The printed maximum always returns the unprojected value. The question with the corrected minimum remains open. [Paper, pp. 39–40](https://arxiv.org/pdf/2307.15380v3#page=39) · [Lean statements and counterexamples](TightJoints/SetTheory/PrintedStatements.lean)
- **Sections 7.2–7.3.** The two cardinalities in the opening construction of Section 7.2 are $28n^6$ and $14n^4$. In Section 7.3 the block beginning at $4i+1$ uses indices starting at $i=0$. [Paper, pp. 40–41](https://arxiv.org/pdf/2307.15380v3#page=40)
- **Section 7.4.** In the sentence giving the sharp constant $\sqrt2$, assume the three edge families are pairwise disjoint. This is the author's intended hypothesis for that sentence. The rainbow-triangle theorem gives the upper bound, and the three perfect matchings of $K_4$ attain it. [Paper, p. 42](https://arxiv.org/pdf/2307.15380v3#page=42) · [Sharp constant in Lean](TightJoints/SetTheory/ConstructionsColors.lean#L55)
