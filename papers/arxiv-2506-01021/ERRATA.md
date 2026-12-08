# Errata

These corrections refer to arXiv v2 of *Even-degeneracy of a random graph*. [Paper](https://arxiv.org/abs/2506.01021v2)

### Introduction, paragraph preceding Theorem 1.1

In the two historical upper bounds for $G(n,1/2)$, specify the event that the graph has an even number of edges and is not even-decomposable. Without the even-edge restriction, every graph of odd size contributes to the failure event, giving probability at least $1/2$ for $n\ge 2$. Conditioning on even size gives the same asymptotic upper bounds, since that event also has probability $1/2$. [Introduction, p. 1](https://arxiv.org/pdf/2506.01021v2#page=1) · [Janzer and Yip, Definition 1.3 and Theorems 1.5 and 1.7](https://arxiv.org/html/2409.11152v2#S1)

### Section 2, probability of even degree

A fixed vertex of $G(n,p)$ has $n-1$ possible neighbors. Replace $n$ by $n-1$ in the binomial coefficient, upper summation limit, and exponent of $1-p$. The probability is $(1+(1-2p)^{n-1})/2$, which tends to $1/2$ for every fixed $0<p<1$. [Display at the top of p. 3](https://arxiv.org/pdf/2506.01021v2#page=3) · [Exact Bernoulli parity probability](EvenDegeneracy/Random/Bits.lean#L56)

### Definition 3.8, Lemma 3.9 and Corollary 3.12

Require the private-coordinate bound for every $1\le j\le r$, with the union after the last set understood to be empty. This adds the condition $|A_r|\ge\eta$ used in the base case of Lemma 3.9. For $r=1$, the printed definition allows $A_1=\varnothing$ for every positive $\eta$. Its parity is then always zero. Taking the identity change of basis gives the same counterexample to Corollary 3.12. The corrected layering condition suffices for both proofs. [Source, pp. 5–6](https://arxiv.org/pdf/2506.01021v2#page=5) · [Lemma 3.9 counterexample](EvenDegeneracy/Random/Transform.lean#L46) · [Corollary 3.12 counterexample](EvenDegeneracy/Random/ParityStatements.lean#L28) · [Corrected lemma](EvenDegeneracy/Random/Layered.lean#L44) · [Corrected corollary](EvenDegeneracy/Random/Transform.lean#L29)

### Proof of Proposition 4.3, after Claim 4.10

Apply the concentration estimate to the rounds whose pivot belongs to $U$. Claim 4.10 gives the near-fair parity bound for those rounds. The degree parities on $A$ are part of the original conditioning. For example, when $G[A]$ has no edges and all prescribed degrees on $A$ are even, every initial pivot is removed without a helper. If $|A|>2n^{3/4}$, the first $|A|$ rounds then lie outside the printed interval with probability one. Such sizes are admissible for arbitrarily large $n$, for instance at $\alpha=1/16$. [Proposition 4.3](https://arxiv.org/html/2506.01021v2#S4.SS3) · [Conditional probability and admissible sizes](EvenDegeneracy/InitialRounds.lean)

At a prefix with $a$ pivots from $A$, the number of helpers used in those rounds differs from $a/2$ by at most $a/2$. Including the $U$-round deviation gives the full-prefix tolerance $n^{3/4}+|A|/2$. Since $|A|\le n^{1-2\alpha}$ with fixed $\alpha>0$, this tolerance is $o(n)$, as the statement of Proposition 4.3 requires. [Prefix estimate](EvenDegeneracy/InitialRounds.lean)

### Definition 5.2

In the formula for $T_C^P$, replace $V_B$ by $V_C$. The C-side construction uses its own surviving vertex set. [Definition 5.2, p. 20](https://arxiv.org/pdf/2506.01021v2#page=20) · [Lean definition](EvenDegeneracy/Stars/Side.lean#L30)

### Remark 5.14

The last paragraph asserts that $B^Q$ is disjoint from $T_B^P$. By Definition 5.2, a late vertex $\beta\in B^Q$ belongs to $T_B^P$ whenever it lies outside the first $\eta$ blocks and the reserve. In that case the block containing $\beta$ is first queried after all $\eta$ early vertices in $B^P$ have been deleted. Thus its current star has no leaf in $B^P$ and misses $\Sigma_1$. If $\beta\notin T_B^P$, the star misses $\Sigma_1$ by the definition of its shores. This proves equation (5.9). [Remark 5.14, p. 26](https://arxiv.org/pdf/2506.01021v2#page=26) · [Timing of the query](EvenDegeneracy/Stars/Side.lean#L117) · [Equation (5.9)](EvenDegeneracy/Stars/Classification.lean#L58)

### Proof of Observation 5.17

In the two sums following “On the other hand”, replace $\mathcal Q$ by $\mathcal Q_1$. The early-center family $\mathcal Q_1$ counts each edge of $\Sigma_1$ once, as the statement of the observation requires. [Proof, p. 29](https://arxiv.org/pdf/2506.01021v2#page=29) · [Lean parity identity](EvenDegeneracy/Stars/Rectangles.lean#L21)
