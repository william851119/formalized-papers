# Source notes on Digital almost nets

These notes concern Theorem 2 in arXiv:2102.12872v3 and in *The Electronic Journal of Combinatorics* 29(4), P4.27 (2022). [arXiv, p. 2](https://arxiv.org/pdf/2102.12872v3#page=2) · [Journal, pp. 2–3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i4p27/pdf/#page=2)

## The missing level hypothesis in Theorem 2

Add $n\ge d\ge2$ to the theorem’s hypotheses, where the net has $mq^n$ points and the basic boxes have volume $q^{-n}$. In the proof, the rank argument chooses a box whose first coordinate has depth $n-2k$. The lemma assumes $n\ge d$ and allows integers $1\le k\le d/2$. For each individual choice of $k$, it suffices for the level to satisfy $n\ge2k$. [arXiv Lemma 4, p. 6](https://arxiv.org/pdf/2102.12872v3#page=6) · [Journal Lemma 9, p. 7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i4p27/pdf/#page=7)

In base two, take the origin and the point with every coordinate equal to $1/2$. A dyadic box of volume $1/2$ restricts exactly one coordinate to one of its two halves. It contains exactly one of the two points, in every positive dimension. Thus $m=n=1$ gives an exact net. At $\varepsilon=1/8$ the first conclusion would force $m$ to grow at least as a positive constant times $\log d$ for $d\ge16$. The same example with $\varepsilon=0$ contradicts the last, exponential conclusion for fixed $0<c<1/8$. [Diagonal exact net](AlmostNets/SmallLevel.lean#L33) · [Refutation of the unrestricted bound](AlmostNets/LowerErratum.lean#L16)

## The error range in the first lower bound

For the first positive-error estimate, add $\varepsilon<1/4$, the range of the rank lemma used in the proof. Without an upper restriction away from one, the factor $1/\log(1/\varepsilon)$ is unbounded. For instance, fix a dimension, base and level $n\ge d$, and take the grid with one point in every product of intervals of depth $n$ in each coordinate. Every basic box of level $n$ has the same number of points in this grid. This single exact net qualifies at every larger tolerance. As $\varepsilon$ tends to one from below, the printed lower bound diverges although the net and $m$ are fixed. The same construction in each dimension permits a sequence of tolerances tending to one fast enough to defeat a uniform asymptotic constant. [First regime and proof](https://arxiv.org/pdf/2102.12872v3#page=8) · [Exact grid](AlmostNets/LargeError.lean#L23) · [Refutation at large tolerances](AlmostNets/LargeError.lean#L48)

## Small levels in the proof of Theorem 1

The first probability calculation in the proof of arXiv Claim 5 (journal Claim 8) fixes one target polynomial $u$. Its favorable centers are exactly $u-f$ with $f\in I_{n-dt}$. For $n\ge dt$ there are $q^{n-dt}$ such centers among $q^{n+dt}$, as the proof requires. For $n<dt$ there is only one favorable center, $h=u$. Summing over the $q^{dt}$ distinct targets from the preceding claim gives the all-level hit probability $q^{-\min(n,dt)}$. [arXiv proof, p. 6](https://arxiv.org/pdf/2102.12872v3#page=6) · [Journal proof, p. 6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i4p27/pdf/#page=6)

Split the construction at $n=2dt$, where $t=\lceil 2\log_q d+2\rceil$. The proof uses blocks indexed by polynomials of degree below $n-dt$ and asserts an exact net at level $n-2dt$. For $n<dt$ the block consists of a single polynomial, and the hit probability for an actual target is $q^{-n}$. With $q=d=2$ and $n=1$ this is $1/2$, while Claim 5 gives $2^{-8}$. [arXiv Claim 5 and the sampling step, p. 6](https://arxiv.org/pdf/2102.12872v3#page=6) · [Actual probability](AlmostNets/BlockRange.lean#L76) · [Counterexample](AlmostNets/BlockRange.lean#L132)

Use the polynomial-block proof for $n\ge2dt$. For $n<2dt$, sample independently from the finite depth-$n$ grid. A union bound over its level-$n$ basic boxes gives the required counts, and perturbing repeated points within grid cells preserves them. The whole cube supplies the coarser exact net at level zero, with $M=mq^n\le mq^{2dt}$. This proves Theorem 1 with its printed constants for all positive levels. [Small-level construction](AlmostNets/SmallSampling.lean#L21) · [Theorem 1](AlmostNets/TheoremOne.lean#L35)

The number of distinct points in a single block is $q^{\max(n-dt,0)}$. An exact net of multiplicity $q^{dt}$ needs at least $q^{dt}$ points even at level zero. For $n\ge2dt$ the CRT counts give this multiplicity at level $n-2dt$. Thus $n\ge2dt$ is necessary and sufficient for the actual single block to be an exact net of the printed multiplicity. [Exact block criterion](AlmostNets/BlockRange.lean#L152) · [Refutation of the unrestricted assertion](AlmostNets/BlockRange.lean#L197)

## The polynomial-error consequence

With $n\ge d$ and $0<\varepsilon<1$, the polynomial-error conclusion $m=\Omega_{q,t}(\varepsilon^{-2})$ holds throughout the natural error range. At $\varepsilon<1/4$ the rank argument applies. At $1/4\le\varepsilon<1$ every tested box has positive occupancy, so its integer count is at least one. The upper counting inequality gives $m\ge 1/(1+\varepsilon)>1/2$, hence $m\varepsilon^2\ge 1/32$. The smaller of this constant and the rank estimate works even for sequences crossing $1/4$ infinitely often. [Box occupancy](AlmostNets/TheoremTwo.lean#L47) · [Polynomial-error bound](AlmostNets/TheoremTwo.lean#L57)
