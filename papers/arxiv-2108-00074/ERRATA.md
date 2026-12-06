# Source notes for the finite-field Kakeya paper

The locations below refer to `bukh2021.tex` in arXiv:2108.00074v2. The journal directs readers to this article on arXiv. [Versioned paper](https://arxiv.org/pdf/2108.00074v2) · [Discrete Analysis](https://discreteanalysisjournal.com/article/30707-sharp-density-bounds-on-the-finite-field-kakeya-problem)

## The leading homogeneous component in Lemma 9

In the final paragraph of the proof on page 5, replace $P^{(i,0)}(b,1)$ by $P_d^{(i,0)}(b,1)$ in the equality for $Q^{(i)}(b)$. The definition is $Q(x)=P_d(x,1)$. The previous paragraph establishes the required vanishing for the derivative of this top homogeneous component. [Lemma 9](https://arxiv.org/pdf/2108.00074v2#page=5)

## The line coefficient in Lemma 10

On page 5, in the paragraph that translates $p$ to the origin, replace “the $t^{j-|i|}$ coefficient” by “the $t^j$ coefficient” and $\alpha=|i|+j$ by $|\alpha|=|i|+j$. The horizontal Hasse derivative lowers the degree by $|i|$, and the line substitution $x=bt$ sends a homogeneous term of degree $j$ to a multiple of $t^j$. This gives the degree split in (2). [Lemma 10](https://arxiv.org/pdf/2108.00074v2#page=5)

## Ordinary partial derivatives in characteristic p

The introductory sentence before Definition 4 on page 3 applies to repeated differentiation in one variable. In a multivariate polynomial ring, mixed ordinary partial derivatives can survive orders above the characteristic. For instance, in characteristic two, differentiating $x_1x_2x_3$ once in each variable gives $1$. The sentence can read “The $p$th ordinary derivative in any one variable is identically zero in characteristic $p$.” The Hasse derivative definition and the subsequent proof apply in every characteristic. [Definition 4](https://arxiv.org/pdf/2108.00074v2#page=3)
