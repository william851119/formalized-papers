# Source notes

## The middle case in the proof of (4)

On page 4, in the case $k=t-1$, the displayed set of leaves of a tuple in $\Omega_{\rm good}$ omits $z_t$. It should read $\{y_1,\ldots,y_t\}=\{z^*,z_1,\ldots,z_t\}\setminus\{w\}=V(H)\setminus\{w\}$. Both the journal PDF and arXiv v2 print the shorter list. For each of the $t-1$ eligible centers $w$, all $t$ other vertices are adjacent to $w$, and the original clique with $w$ removed supplies the required $(t-1)$-clique. This gives the printed count $(t-1)t!$. [Journal, p. 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i3p59/pdf#page=4) · [arXiv v2, p. 4](https://arxiv.org/pdf/2201.05181v2#page=4)

The four-vertex counterexample takes the complete graph on $\{0,1,2,3\}$ with the edge $0$–$3$ removed. Choose clique $\{0,1,2\}$, extra vertex $3$, and center $1$. Its three leaves are $\{0,2,3\}$, and the printed list contains only $\{2,3\}$. [Counterexample](GLS/MiddleLeaves.lean#L18) · [Corrected leaf set](GLS/MiddleLeaves.lean#L36)
