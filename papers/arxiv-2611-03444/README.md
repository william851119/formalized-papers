# A nearly tight bound on the probability G(n,p) is even-degenerate

Ting-Wei Chao and Bruce Reed. The statement numbers and pages follow the November 2026 preprint. [arXiv:2611.03444v1](https://arxiv.org/abs/2611.03444v1)

<!-- coverage:start -->

**Coverage** — Done

<!-- coverage:end -->

**Our formalization**<br>
For each fixed edge probability $0<p<1$, Theorem 1.1 bounds the probability that $G(n,p)$ fails to be even-degenerate by $\exp(-c_p n/\log\log n)$ for every sufficiently large $n$. A greedy algorithm selects vertices with the required parity. Reserving blocks of untouched vertices gives the two recurrences used to prove the bound. [Lean library](NearlyEven.lean) · [Statement ledger](coverage.json) · [Verification and sources](AUDIT.md) · [Errata](ERRATA.md)

**External formalizations**<br>
The collection’s bibliography records no external Lean formalization of this paper.

In the proof below, $q=\min(p,1-p)$ and $f(n)$ is the largest failure probability among size-$n$ labeled instances. A scan visits the fixed set $W$ before the random set $A$, with $s=\lvert A\rvert$ and $N=\lvert W\cup A\rvert$.

## Main theorem and lower bound

| Paper | Statement | Lean |
| --- | --- | --- |
| [Exponential lower bound in the introduction](https://arxiv.org/pdf/2611.03444v1#page=1) | For fixed $0<p<1$ and all sufficiently large $n$, the failure probability is at least $\exp(-C_p n)$. | [exponential_lower](NearlyEven/LowerBound.lean#L13) · [core_failure_probability](https://github.com/william851119/formalized-papers/blob/942b2518efd34c2499bba91b941b76bd085bb9aa/papers/arxiv-2506-01021/EvenDegeneracy/Random/LowerTheorem.lean#L34) |
| [Theorem 1.1](https://arxiv.org/pdf/2611.03444v1#page=1) | For fixed $0<p<1$ and all sufficiently large $n$, the failure probability is at most $\exp(-c_p n/\log\log n)$ for some $c_p>0$. | [theorem1_1](NearlyEven/Main.lean#L12) · [graph_transfer](NearlyEven/GraphTransfer.lean#L55) · [tape_law](NearlyEven/PrefixLaw.lean#L38) |

## Proof of the upper bound

| Paper | Statement | Lean |
| --- | --- | --- |
| [Labeled selections and the first two vertices](https://arxiv.org/pdf/2611.03444v1#page=2) | Selecting a zero-labeled vertex preserves parity. A prescribed first pair extends to an even-degeneracy order exactly when the remaining labeled graph admits a good order. | [good_after_pair_iff](NearlyEven/FirstPair.lean#L74) · [parity](NearlyEven/LabelParity.lean#L41) · [labels](NearlyEven/Basic.lean#L63) |
| [Definition 2.1](https://arxiv.org/pdf/2611.03444v1#page=2) | A size-$n$ instance fixes the graph on $X$ and a family of leftovers. Edges meeting the reserve and the reserve bits are independent. The instance fails if some permitted leftover gives even parity and has no good order. | [Instance](NearlyEven/Instance.lean#L11) · [fails](NearlyEven/Instance.lean#L55) · [failureRate](NearlyEven/Instance.lean#L73) · [failureRate_attained](NearlyEven/Maximum.lean#L56) |
| [Lemma 2.2](https://arxiv.org/pdf/2611.03444v1#page=3) | For positive $s,m,b$ with $s_0\le s\le m^{4/3}$, set $n=s+bm$ and $\varepsilon=e^{2n^{3/4}}(1-q)^{s/2}$. Then $f(n)\le f(m)^b+\varepsilon$ and $1-f(n)\ge(1-f(m))(1-\varepsilon)$. | [lemma2_2](NearlyEven/Recursion.lean#L55) · [family_scan](NearlyEven/FamilyScan.lean#L14) · [child_fails_of_parent](NearlyEven/ChildReduction.lean#L52) · [block_assembly](NearlyEven/BlockAssembly.lean#L87) |
| [Lemma 2.3](https://arxiv.org/pdf/2611.03444v1#page=3) | For every sufficiently large $n$, the maximum failure probability $f(n)$ is strictly below one. | [lemma2_3](NearlyEven/BaseExistence.lean#L20) · [good_tape_of_scans](NearlyEven/CompletionTape.lean#L68) · [failure_le_of_success](NearlyEven/InstanceMass.lean#L35) |
| [Greedy scanning algorithm](https://arxiv.org/pdf/2611.03444v1#page=3) | In each round, select the first remaining vertex labeled zero. This gives a legal selection sequence and leaves every remaining vertex labeled one. | [transcript](NearlyEven/ScanPrefix.lean#L38) · [run](NearlyEven/Greedy.lean#L111) · [terminal](NearlyEven/Greedy.lean#L108) · [query_probability](NearlyEven/QueryExposure.lean#L25) |
| [Lemma 2.4](https://arxiv.org/pdf/2611.03444v1#page=3) | If $A$ has $s$ vertices, at most $(s+1)^{2t+1}$ subsets of $A$ differ from an ordered suffix in at most $2t$ places. | [lemma2_4](NearlyEven/Suffixes.lean#L59) · [mem_family](NearlyEven/Suffixes.lean#L18) · [errors_card](NearlyEven/Suffixes.lean#L39) |
| [Lemma 2.5](https://arxiv.org/pdf/2611.03444v1#page=4) | For all sufficiently large $s$ and $t=\lceil\sqrt{s}\rceil$, the probability that the leftover lies outside the suffix family is at most $N^2(1-q)^{s/2}$. | [lemma2_5](NearlyEven/ScanEstimate.lean#L53) · [scan_union](NearlyEven/ScanEstimate.lean#L10) · [ordered_obstruction](NearlyEven/Inversions.lean#L12) |
| [Claim 2.6](https://arxiv.org/pdf/2611.03444v1#page=4) | Each $x\in W$ survives the scan with probability at most $N(1-q)^s$. | [claim2_6](NearlyEven/SurvivorBound.lean#L106) · [stopped_bound](NearlyEven/SurvivorBound.lean#L35) · [terminal_cost](NearlyEven/TerminalQueries.lean#L12) |
| [Claim 2.7](https://arxiv.org/pdf/2611.03444v1#page=4) | Suppose $Q_1,Q_2\subseteq A$ each have at least $t+1$ vertices, and every vertex of $Q_1$ precedes every vertex of $Q_2$. The probability of retaining all of $Q_1$ and selecting all of $Q_2$ is at most $(1-q)^{(t+1)^2}$. | [claim2_7](NearlyEven/SelectedBound.lean#L39) · [checkpoints_unique](NearlyEven/ScanCheckpoints.lean#L26) |
| [Claim 2.8](https://arxiv.org/pdf/2611.03444v1#page=6) | A single assignment of the reserved edges and bits completes every even-parity survivor set $R\subseteq A$, for every graph inside $A$. | [claim2_8](NearlyEven/CompletionRun.lean#L86) · [attach_gadget](NearlyEven/CompletionGraph.lean#L48) · [finish_star](NearlyEven/CompletionModel.lean#L56) |
| [Proposition 2.9](https://arxiv.org/pdf/2611.03444v1#page=7) | Some $c_0>0$ satisfies $f(n)\le1-c_0$ for every $n\ge n_0$. | [proposition2_9](NearlyEven/ScalarGap.lean#L50) · [shrink](NearlyEven/ScalarRecurrence.lean#L19) |
| [Proposition 2.10](https://arxiv.org/pdf/2611.03444v1#page=7) | Some $c>0$ satisfies $f(n)\le\exp(-cn/\log\log n)$ for every $n\ge n_0$. | [proposition2_10](NearlyEven/ScalarDecay.lean#L47) · [scalar_reduction](NearlyEven/ScalarBlocks.lean#L92) · [error_exp](NearlyEven/ScalarRecurrence.lean#L35) |
