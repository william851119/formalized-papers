# External audit of the finite-field Kakeya bound

Eonwoo Yoo’s endpoint matches Theorem 1 of arXiv:2108.00074v2. Its input is a finite subset of $F^n$ over an arbitrary finite field. For each nonzero direction $v$, the hypothesis requires a point $a$ with $a+tv$ in the set for every scalar $t$. Quantifying over nonzero vectors repeats each projective direction without changing the condition. The conclusion uses rational arithmetic and the actual field cardinality $q$. It gives the bound $q^n/(2-1/q)^{n-1}$ for every positive dimension $n$, including the separate one-dimensional case. [Paper](https://arxiv.org/html/2108.00074v2#S1) · [Kakeya definition](https://github.com/yooeonwoo/kakeya-finite-lean/blob/98c3dce17c900edea26a1c29c7747f7aad519b00/KakeyaFinite/Defs.lean) · [Solution](https://github.com/yooeonwoo/kakeya-finite-lean/blob/98c3dce17c900edea26a1c29c7747f7aad519b00/Solution.lean)

The proof follows the paper’s polynomial argument. It records derivatives of the restricted polynomial along each selected nonhorizontal line. Vanishing along the lines and a direction-grid argument recover all coefficients, giving an injective linear map on the truncated monomial space. Its target counts the low-order coefficients once per point of the set and the remaining coefficients once per incidence. Finite binomial estimates and a limit comparison yield the denominator in Theorem 1. The development concentrates on this theorem. Section 2’s distinct three-dimensional argument and the discussion of constructions in Section 4 have no separate corresponding proof in the linked package. [Direction-grid recovery](https://github.com/yooeonwoo/kakeya-finite-lean/blob/98c3dce17c900edea26a1c29c7747f7aad519b00/KakeyaFinite/Proof.lean#L441) · [Counting argument](https://github.com/yooeonwoo/kakeya-finite-lean/blob/98c3dce17c900edea26a1c29c7747f7aad519b00/KakeyaFinite/Proof.lean#L748) · [Dimension estimate](https://github.com/yooeonwoo/kakeya-finite-lean/blob/98c3dce17c900edea26a1c29c7747f7aad519b00/KakeyaFinite/Proof.lean#L813)

The upstream package has a challenge template and a separate solution with the same declaration name. The solution imports its own definition file and the proof module. The completed proof is the declaration from `Solution`. Its pinned compiler is Lean 4.35.0-rc2 and the exact mathlib revision is `065356127b1dc0016f66b7283ce0ce2c4055aa55`. [Dependency lock](https://github.com/yooeonwoo/kakeya-finite-lean/blob/98c3dce17c900edea26a1c29c7747f7aad519b00/lake-manifest.json)

## Proof checks

On December 8, 2026, Codex compared the paper with the elaborated Lean statement and checked an independent restatement in which the line condition is expanded. Lean compiled and replayed all four upstream solution modules at their pinned versions. The transitive axiom audit covered all 164 declarations in those modules. The endpoint uses `propext`, `Classical.choice` and `Quot.sound`. [Checked definition](https://github.com/yooeonwoo/kakeya-finite-lean/blob/98c3dce17c900edea26a1c29c7747f7aad519b00/KakeyaFinite/Defs.lean#L32) · [Checked theorem](https://github.com/yooeonwoo/kakeya-finite-lean/blob/98c3dce17c900edea26a1c29c7747f7aad519b00/Solution.lean#L32) · [Upstream license](https://github.com/yooeonwoo/kakeya-finite-lean/blob/98c3dce17c900edea26a1c29c7747f7aad519b00/LICENSE)

To reproduce the main declaration check from the pinned upstream checkout, run the following in a POSIX shell with Lean’s toolchain manager installed.

```sh
lake exe cache get
lake build KakeyaFinite Solution
printf 'import Solution\n#print axioms Kakeya.kakeya_finite\n' | lake env lean --stdin
lake env leanchecker KakeyaFinite Solution
```
