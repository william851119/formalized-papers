# Errata

## Theorem 1.5 and the endpoint for the two-center construction

Theorem 1.5 on page 2 gives $n\ge s+3$. Take $d=4$, $s=3$ and $n=6$. Each 5-set is the complement of a single vertex, and five such sets form a full star. More generally, equality forces a full star at every positive $n\le d+2$. Replace the lower endpoint with $n\ge d+3$. In §3.1 choose $m=s+2$, or use any $s+2\le m\le n-d+s-1$. This upper limit allows a $d$-set with fewer than $s$ vertices in the distinguished interval. [not_printedNonstar](UniformWitnesses/SourceStatements.lean#L16) · [equality_below_threshold](UniformWitnesses/Boundary.lean#L38) · [section3_1](UniformWitnesses/NonStar.lean#L10) · [theorem1_5](UniformWitnesses/NonStar.lean#L38)

## Claim 2.12 and the last count in Theorem 1.4

Claim 2.12 on page 7 bounds the sum of whole fibers by $O_d(L/n)$ for $L=|F^*\setminus F|$. A full star of triples can have a nonempty expanded fiber with a two-point model core. Assign a witness $\{b\}$ to just one triple containing $b$ and choose a different noncentral witness for the others. The exceptional model has one residual set and no sunflower replacement. Here $L=0$ even though the fiber contributes a member. The construction works on arbitrarily large ground sets. [claim2_12_boundary](UniformWitnesses/FiberBoundary.lean#L114) · [not_printedWholeFibers](UniformWitnesses/SourceStatements.lean#L46)

Count the fiber members outside $F^*$ instead. Each contributing fiber supplies a core avoiding the star center, so counting star members that avoid this core proves the desired bound. In the final count, each singleton-fiber member outside the star and each restricted forbidden face consumes a distinct missing star member. This gives (2) with the extra retained-star error removed. Theorem 1.4 follows with its printed hypotheses and conclusion. [System.claim2_12_outside](UniformWitnesses/ThinFibers.lean#L60) · [System.restricted_capacity](UniformWitnesses/Restricted.lean#L38) · [System.equation2](UniformWitnesses/LastCounts.lean#L43) · [theorem1_4](UniformWitnesses/Extremal.lean#L88)

## Two intermediate counts

**The deletion equality after Lemma 2.4, page 5.** A member can belong to fibers with different centers. Eight triples through two common points can produce sixteen distinct deletion images after the specified sunflower reductions. Choose one presentation for each member. The parent is unique, so $|F_1|\le |E|$, which suffices for Corollary 2.5. [DeletionBoundary.strict_image_count](UniformWitnesses/DeletionBoundary.lean#L118) · [not_printedDeletionCount](UniformWitnesses/SourceStatements.lean#L23) · [System.F1_card_le_E](UniformWitnesses/Injection.lean#L70) · [System.corollary2_5](UniformWitnesses/Injection.lean#L79)

**The multiplicity in the proof of Claim 2.9, page 6.** Witnesses in an ordered pair may overlap. For $d=4$, $s=2$, use the four edges of a cycle on a four-set as witnesses. Give each witness its own center and six disjoint private pairs. The four-set is forbidden for at least twelve ordered pairs, exceeding the printed bound of six. Replace $\binom ds\binom{d-s}s$ by $\binom ds^2$. The latter bounds all ordered pairs of $s$-subsets, and the asymptotic statement of Claim 2.9 follows. [PairBoundary.sunflower_step](UniformWitnesses/PairBoundary.lean#L41) · [PairBoundary.printed_multiplicity_fails](UniformWitnesses/PairBoundary.lean#L104) · [not_printedMultiplicity](UniformWitnesses/SourceStatements.lean#L34) · [System.claim2_9](UniformWitnesses/ApproxModal.lean#L85)

## Minor corrections

**Claim 2.3, page 4.** Sum the extension count over cores $A$ in the model, using $d+1-s-|A|$ for the number of remaining elements. [System.claim2_3](UniformWitnesses/FiberCount.lean#L16)

**Proposition 2.7, page 6.** The exact identity is $|F^*\setminus F|=|F^*|-|F|+|F\setminus F^*|$. The plus sign gives the estimate used in the next line. [System.symmDiff_count](UniformWitnesses/ApproxFibers.lean#L54)

**Choice of a witness in the second single-center class, page 9.** Choose the $s$-subset of the tail with at least $d-s+1$ points above $m$. The number of tail points available there can exceed $s$, so this choice need only include the stated minimum. [Construction.two_witness](UniformWitnesses/TwoCenters.lean#L33)
