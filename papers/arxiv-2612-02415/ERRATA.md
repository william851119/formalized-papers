# Source corrections for the finite-field Nikodym paper

The locations refer to `main.tex` in arXiv:2612.02415v1. [Versioned source](https://arxiv.org/src/2612.02415v1)

## Field sizes in Theorem 1.2

Theorem 1.1 on page 2 gives the weak Nikodym lower bound over every prime power. The reformulation immediately following it quantifies over primes at line 232. To make the claimed equivalence literal, replace “prime” by “prime power” in Theorem 1.2. Section 2 works over the algebraic closure of the finite field and its incidence argument applies to all finite fields. The construction in Theorem 1.3 retains the prime-field hypothesis. [Paper, pp. 2–4](https://arxiv.org/pdf/2612.02415v1#page=2)

## Degree inequality in the proof of Lemma 2.5

On page 6, line 370 of the source, membership in the space of polynomials of degree at most $(q-1)n-1$ gives $\deg f\le(q-1)n-1$. Change the printed strict inequality to this weak inequality. This gives the strict bound $\deg f<(q-1)n$ used in the root count. [Paper, p. 6](https://arxiv.org/pdf/2612.02415v1#page=6)

## Local interpolation in the proof of Lemma 2.6

At line 405, the displayed polynomial used to isolate $p$ can have nonconstant terms in its residue modulo $\mathfrak m_p^n$. For instance, take $q=2$, $n=3$, and $p=(0,0)$. Restricting to $y=0$ gives $(1-x)^3=1+x+x^2$ modulo $x^3$ over every characteristic-two coefficient field. More generally, for any prime power $q$, take $n=q+1$ and restrict the selector at the origin to a coordinate axis. The coefficient of $x^{q-1}$ in $(1-x^{q-1})^{q+1}$ is $-(q+1)=-1$ in the coefficient field. Since $q-1<n$, it survives reduction modulo $x^n$. The constant term is one, so the residue at $p$ is a unit. The residues at all other grid points are zero, as required.

**Suggested replacement.** Choose $N=q^e\ge n$ and define $E_a=\prod_i(1-(x_i-a_i)^{q-1})^N$ for each grid point $a$. Frobenius gives $(1-(x_i-a_i)^{q-1})^N=1-(x_i-a_i)^{(q-1)N}$, so $E_a\equiv1\pmod{\mathfrak m_a^n}$. For $b\ne a$ some coordinate differs, and that factor before exponentiation lies in $\mathfrak m_b$. Its $N$th power lies in $\mathfrak m_b^n$. Given representatives $g_a$ of any prescribed jets, $\sum_a E_ag_a$ realizes all of them simultaneously.

The Chinese remainder theorem for the pairwise comaximal ideals $\mathfrak m_a^n$ also gives this unrestricted surjectivity directly. The subsequent degree reduction by $x_i^q-x_i$ then gives the stated bound $q(n-1)+(q-1)d$. [Paper, pp. 6–7](https://arxiv.org/pdf/2612.02415v1#page=6)

The Lean theorem `Nikodym.selector_not_one_at_order_card_succ` proves the failure on the full two-dimensional grid over every finite field and every coefficient field extending it. The theorem `frobeniusSelector_at` verifies the suggested edit for every $q^e\ge n$, and `interpolate_with_frobenius` proves that it realizes the prescribed jets. A second proof uses $1-(1-g^n)^n$, where $g$ is the original grid indicator. [Uniform counterexample](Nikodym/SelectorErratum.lean) · [Frobenius repair](Nikodym/FrobeniusSelector.lean) · [Second interpolation proof](Nikodym/JetInterpolation.lean)
