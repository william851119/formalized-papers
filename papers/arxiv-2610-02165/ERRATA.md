# Errata for arXiv v1

## Proposition 6.16

Add $d_{\mathrm{TV}}(P_B,P_{B'})$ to the bound $\varepsilon_1+\varepsilon_2$. If $B$ and $B'$ have the same law, the printed bound follows. In general the additional term is at most $\min(\varepsilon_1,\varepsilon_2)$ by projection. This preserves the orders of all error estimates used to prove Theorem 6.19. [Proposition 6.16, pp. 29–30](https://arxiv.org/pdf/2610.02165v1#page=29) · [Corrected inequality](ColorfulKK/JointVariation.lean) · [Stability proof](ColorfulKK/StabilityTheorem.lean)

The issue is the step that combines two extended couplings over $(B,B')$. Conditional independence of the outer variables given the pair $(B,B')$ can disappear after one of the two conditioning variables is forgotten. Thus the proposed coupling can have the prescribed adjacent pairs while giving a different law for the triple. In the binary counterexample both adjacent-pair distances are $1/5$ and the triple distance is $7/15>2/5$. [Checked counterexample](ColorfulKK/CouplingBoundary.lean) · [Refutation](ColorfulKK/PrintedGluing.lean)

## Other corrections

- In Remark 3.3, recover the choice of resampling from the unordered pair **and the original ordered triangle**. The conditional entropy in the same sentence already conditions on the triangle. [Page 10](https://arxiv.org/pdf/2610.02165v1#page=10)
- In the first paragraph of Section 3.2, include $Y_i$ in the conditioning variables for $Z_{i+1}$. In the chain-rule display in the proof of Theorem 3.5, use $H(Z_{i+1}\mid X_1,X_2,X_3,Y_i)$ for the second summand. The sampling prescription above that display gives this conditional law. [Section 3.2](https://arxiv.org/pdf/2610.02165v1#page=10) · [Theorem 3.5](https://arxiv.org/pdf/2610.02165v1#page=12)
- In the proof of Lemma 6.5(g), the third line should read $H(X_2\mid X_1)-\log_2 r-\varepsilon$. Subtracting $\log_2(r-1)$ from $\log_2((r-1)/r)$ gives the minus sign. The statement of (g) follows using (f). [Page 25](https://arxiv.org/pdf/2610.02165v1#page=25)
- In Proposition 6.18 use a weak inequality for the cutoff defining $S_p$. With zero joint distance every conditional distance on the support is zero, so a strict cutoff would give the empty set. The strict cutoff works when the joint distance is positive. [Page 30](https://arxiv.org/pdf/2610.02165v1#page=30) · [Both versions](ColorfulKK/MixtureVariation.lean)
- In the proof of Lemma 6.24, reconstruct the original triangle conditional on the replacement vertex, the retained vertices and the recorded edge colors. Appending this same conditional law to both distributions preserves the variation bound. For Lemma 6.27, compare the first endpoint using Lemma 6.23 and the corrected Proposition 6.16, then exchange the two ordered classes and apply the union bound. [Lemma 6.24](https://arxiv.org/pdf/2610.02165v1#page=32) · [Lemma 6.27](https://arxiv.org/pdf/2610.02165v1#page=34)
