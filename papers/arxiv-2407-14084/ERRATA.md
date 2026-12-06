# Source corrections

## E1. Coordinate order on page 2

**Source.** In arXiv:2407.14084v1, §2.2, p. 2, the sentence immediately after the definition of $T_x$ asserts membership in $S_{v_r}$. [Versioned PDF, p. 2](https://arxiv.org/pdf/2407.14084v1#page=2)

**Fix.** Swap the first two coordinates of that tuple. Leave the last four coordinates as printed.

| | Tuple in the membership assertion |
| --- | --- |
| Printed on p. 2 | $(v_b,v_g,u,v'_r,v'_g,v'_b)$ |
| Corrected | $(v_g,v_b,u,v'_r,v'_g,v'_b)$ |

**Reason.** An ordered triangle $(x,x_1,x_2)$ requires the edge $xx_1$ to be blue and $xx_2$ to be green. At $x=v_r$, the blue edge joins $v_r$ to $v_g$, and the green edge joins $v_r$ to $v_b$. Figure 1 shows these colors. The proof of Theorem 1.1 already uses the corrected tuple at the top of p. 3. Expressions for the entropy of a list of variables can order them either way. [Versioned PDF, p. 3](https://arxiv.org/pdf/2407.14084v1#page=3)

`Rainbow.Sampling.refute_printedOrderClaim` disproves the printed assertion even when null events may be excluded. On the three-vertex rainbow triangle the experiment has positive total mass, and every sampled tuple contradicts the required blue edge in the first slot. `Rainbow.sampledSource_coordinates` proves membership with the corrected coordinates. This entry records a correction identified during formalization. [Refutation](Rainbow/Entropy/PrintedOrder.lean) · [Corrected membership](Rainbow/Membership.lean) · [Claim ledger](coverage.json)
