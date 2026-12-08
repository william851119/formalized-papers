# Independent audit of the Google DeepMind affine-flat formalization

**Paper.** Ting-Wei Chao, Zixuan Xu and Dmitrii Zakharov, *Asymptotically sharp bounds for affine subspace statistics in* $\mathbb F_2^n$, arXiv v1, July 28, 2026. The submitted TeX file is named `paper-v2.tex`. The PDF has SHA-256 `e1183390e4aa3871acfde4859f8d3f42daa5a5b52e7a64656a6c16a59f6a8a7f`. [arXiv v1](https://arxiv.org/abs/2607.25920v1) · [PDF](https://arxiv.org/pdf/2607.25920v1)

**External project.** Google DeepMind’s `formal-papers-2026`, commit `8cd73ceae7ea5b64c09aafdc37ce69971b5175cc`, package `arxiv/2607.25920`. The package’s Git tree is `6e1b3caffdb1f37690d30d1988b31f117d12f14d`. [Pinned project][project] · [External code license][license]

## Statement correspondence

**Theorems 1.2 and 1.3 match the paper, and both proof strategies are present.** The ambient field in both is $\mathbb F_2$. The optimization ranges over all subsets and all affine $d$-flats of $\mathbb F_2^n$. Maximization is attained for each finite $n$, and the limit in $n$ is proved to exist. The coordinate-subcube problem mentioned in the introduction remains open. [Density][density] · [Attainment][attain] · [Limit][limit]

| Paper item | Comparison with Lean |
|---|---|
| Proposition 1.1, p. 1 | A union of $j$ parallel fibers gives the finite lower bound. Taking $n\to\infty$ gives the product from $k+1$ to $d$. Its linear approximation has error at most $2^{-2k}$. The lower bound also holds for even $j$ and $j=0$ whenever $k\le d$ and $j2^k\le 2^d$. [Finite bound][finite-lower] · [Limit product][product] · [Error][lower] |
| Theorem 1.2, p. 2 | Positive odd $j$, $j2^k\le 2^d$, and sufficiently large $k$. The threshold and error constant precede all of $d,k,j$ in the quantifiers. The absolute error is bounded by $C2^{-3k/2}$. The relative-error consequence separately requires both $k$ and $d-k$ to grow. [Upper bound][upper] · [Two-sided estimate][main] · [Relative error][relative] |
| Theorem 1.3, p. 2 | For every $d\ge1$, the maximum limiting singleton probability is $(1-2^{-d})^{2^d-1}$. It converges to $e^{-1}$ as $d\to\infty$. The probability and limit use the same `lambdaStarLimit` as Theorem 1.2. [Exact value][single] · [Limit][single-limit] |
| Theorem 2.1, p. 3 | Bose–Burton is specialized to an $r$-flat in binary projective space, represented by a linear subspace of dimension $r+1$. The binary nonzero-vector version used subsequently is proved too. [Projective version][bose] · [Vector version][bose-vec] |
| Lemma 2.2, p. 3 | For every finite-dimensional $\mathbb F_2$-space and nonempty subset $S$, the support of the unnormalized transform of its indicator has size at least $2^{\dim H-\nu_2(\lvert S\rvert)}$. The zero frequency is included. The proof uses coset inversion and the projective blocking bound. [Coset inversion][coset] · [Fourier support][support] |
| Proposition 3.1, p. 4 | The exact finite estimate uses $n=d+a$, $2\le a\le k$, and the stated positivity, oddness and size hypotheses. The factors $1-2^{-a}$ and $\prod_{i=1}^{a-1}(1-2^{i-k})$ are both present. [Finite estimate][finite] |
| Definition 3.2, p. 4 | A nice $a$-subspace meets the Fourier support in exactly $\{0,\gamma\}$ for some nonzero $\gamma$. [Definition][nice] |
| Claim 3.3, p. 5 | For every $a$-dimensional $L\subseteq\widehat W$, its extension family has exactly $2^{a^2}$ members. The Lean assumptions on $W,L,n$ follow from the setup of the claim. [Extension family][family] · [Cardinality][extensions] |
| Claim 3.4, p. 5 | At least $2^{a^2-a+1}$ members of a nice extension family are bad. The proof chooses a translating vector, pairs the two cosets and proves at least two bad members per part. [Coset inequality][unequal] · [Forced bad flats][forced] |
| Lemma 4.1, p. 6 | With $d\ge1$, $f\ge0$ and **any** exceptional cube label, the box average with that input replaced by $1$ is bounded by the diagonal average to exponent $(2^d-1)/2^d$. [Box inequality][gowers] |

For Theorem 1.2 the proof takes a low-bad-density $(d+1)$-flat, controls the Fourier support there, counts nice subspaces via their ordered bases, and counts the bad flats they force. Monotonicity then permits the choice $a=\lfloor k/2\rfloor$. For Theorem 1.3 it controls degeneracy in a labeled random cube, compares the full-rank sample with a uniform affine flat, applies the box inequality, and matches the bound by independent Bernoulli inclusion. The Lean upper bound sums over possible singleton labels and bounds each summand. The paper first identifies those summands by symmetry. Both give the same bound. [Nice-subspace count][nice-count] · [Degeneracy][degenerate] · [Labeled-flat comparison][labeled] · [Sum over labels][sum] · [Upper bound][single-upper] · [Bernoulli lower bound][single-lower]

**Scope of equation (2), p. 3.** The paper fixes an arbitrary surjective linear map $\pi\colon\mathbb F_2^n\to\mathbb F_2^{d-k}$. The package proves its finite rank-probability formula and rank–nullity equivalence for the coordinate projection `piProj`. Its count uses a general subspace-intersection theorem. Deducing the printed statement for a supplied arbitrary $\pi$ additionally requires identifying the rank of its kernel and the rank of the restriction. Proposition 1.1 and Theorem 1.2 use the coordinate construction. Theorem 1.3 uses the Bernoulli construction. [Coordinate equivalence][proj-rank] · [Count and probability][proj-count]

The upstream proof draws on independently compiled PaperLib results for subspace counting, Bose–Burton over a finite field and the multilinear Gowers inequality. The affine paper itself specializes to the binary field. [Subspace count](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/LinearAlgebra/FiniteDimensional/SubspaceCount.lean#L634) · [Bose–Burton](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/LinearAlgebra/LinearSet/BlockingSet.lean#L464) · [Gowers inequality](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/NilfactorGowers/GowersBoxNorm.lean#L469)

## Compiler and kernel verification

The upstream README lists an umbrella module `Papers/arxiv_2607_25920.lean`. The pinned Git tree contains eight files inside the directory of that name and no such umbrella file. The declared Lake default target discovers the eight modules by glob. For an interactive import of both main results, use the two imports below. All eight modules declare their public mathematical names in the common namespace `Papers.arxiv_2607_25920`. [Pinned source tree][tree] · [Lake configuration][lake]

```lean
import Papers.arxiv_2607_25920.MainBound
import Papers.arxiv_2607_25920.SingletonCase
```

**Build and proof checks passed.** A fresh build of the eight source modules completed under Lean 4.36.0, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The package files matched the upstream Git blobs. All 13 dependency revisions matched the lock, including PaperLib `73c76b4ba5589d4214cc55baeacc7d3984d29c86` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The nine imported PaperLib files and 26 imported TauCeti files also matched their Git blobs byte for byte. The build reused the official Mathlib cache. [Dependency lock][lock]

- Lean accepted separate statements of the density definition, attainment, the ambient limit, Theorem 1.2 with uniform constants and both conclusions of Theorem 1.3.
- Lean’s native kernel replayed each of the eight compiled modules. The transitive axiom audit covered **679 declarations**, including private helpers and compiler-generated declarations. Their combined axioms were `propext`, `Classical.choice` and `Quot.sound`.
- A separate proof export covered 38 theorems and nine definitions, including both main results and the lemmas on which they depend. Lean’s kernel accepted the exported proof terms and their dependencies starting from an **empty environment**. The exported axiom declarations were precisely the same three.

### Reproducing the checks

With Git, Bash and a Lean installation managed by elan, check out the pinned revision, enter the package, and use its original toolchain and dependency lock. A case-sensitive filesystem accommodates case-distinct names elsewhere in the PaperLib repository.

```bash
git clone --filter=blob:none --no-checkout https://github.com/google-deepmind/formal-papers-2026.git affine-upstream
cd affine-upstream
git sparse-checkout set arxiv/2607.25920
git checkout --detach 8cd73ceae7ea5b64c09aafdc37ce69971b5175cc
cd arxiv/2607.25920
lake env lean --version
lake build
for file in Papers/arxiv_2607_25920/*.lean; do
  mod=${file%.lean}
  lake env leanchecker --verbose "${mod//\//.}" || exit 1
done
```

The following command checks transitive axiom use on every declaration in the eight compiled modules and prints the types of the main conclusions. A successful run reports 679 declarations.

```bash
(
  printf 'module\nimport Lean\n'
  for file in Papers/arxiv_2607_25920/*.lean; do
    mod=${file%.lean}
    printf 'import all %s\n' "${mod//\//.}"
  done
  cat <<'LEAN'
open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  for mod in env.allImportedModuleNames do
    if (`Papers.arxiv_2607_25920).isPrefixOf mod then
      let some i := env.getModuleIdx? mod | throwError m!"missing {mod}"
      let names := env.header.moduleData[i]!.constNames
      for n in names do
        for a in (← collectAxioms n) do
          unless allowed.contains a do throwError m!"{n} depends on {a}"
      total := total + names.size
  logInfo m!"Audited {total} declarations"
#print sig Papers.arxiv_2607_25920.thm_main
#print sig Papers.arxiv_2607_25920.lambdaStarLimit_singleton_eq
#print sig Papers.arxiv_2607_25920.tendsto_lambdaStarLimit_singleton
LEAN
) | lake env lean --stdin
```

<details>
<summary>Replaying the 47 selected declarations and their dependencies from an empty environment</summary>

In the same package directory, run the following with Python 3. The export includes the primitive constants recognized by this pinned release of Lean. The final command prints `Lean default kernel accepts the solution` when the replay succeeds.

```python
import pathlib
import re
import subprocess
import tempfile

prefix = "Papers.arxiv_2607_25920"
modules = [prefix + "." + f.stem for f in sorted(pathlib.Path("Papers/arxiv_2607_25920").glob("*.lean"))]
names = '''grSet affSet lambdaStarA lambdaStar exists_lambdaStarA_eq_lambdaStar
lambdaStar_succ_le lambdaStarLimit tendsto_lambdaStar_atTop ncard_grSet ncard_affSet
piProj range_piProj_comp_subtype_eq_top_iff ncard_surjective_restrict_grSet ncard_inter_piProj_preimage
eq_finite_rank_prob_le_lambdaStar tendsto_finite_rank_prob prod_one_sub_le_lambdaStarLimit
prop_lower prop_lower_asymptotic sum_coset_eq_fourier bose_burton_zmod2 bose_burton_zmod2_vectors
two_adic_fourierSupp_card ncard_S_eq_two_mul_of_rhoFlat_lt rhoFlat_linear_eq_fourierSupp
fourierSupp_card_bounds IsNiceSubspace extFamily ncard_extFamily ncard_inter_coset_ne
forced_bad_of_isNiceSubspace ncard_isNiceSubspace_ge ncard_affSet_eq_two_pow_mul_prod
prop_finite thm_main_upper thm_main thm_main_asymptotic_one_sub lambdaD lambdaD_one_le_diag
degenerateProb_eq_one_sub_prod degenerateProb_lt_pow mul_lambdaStarA_le_labeledSingletonProb
labeledSingletonProb_eq_sum_lambdaD labeledSingletonProb_le le_lambdaStar_singleton
lambdaStarLimit_singleton_eq tendsto_lambdaStarLimit_singleton'''.split()
sysroot = pathlib.Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"], text=True).strip())
source = (sysroot / "src/lean/lake/Lake/CLI/Check.lean").read_text(encoding="utf-8")
section = source.split("def primitiveTargets :", 1)[1].split("def builtinTargets :", 1)[0]
primitives = re.findall(r"^\s*``([\w.]+)", section, re.M)
roots = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", "propext", "Classical.choice", "Quot.sound"]
roots += primitives + [prefix + "." + name for name in names]
with tempfile.TemporaryDirectory() as temp:
    export = pathlib.Path(temp) / "proofs.ndjson"
    with export.open("wb") as output:
        subprocess.run(["lake", "env", "leanexport", *modules, "--", *roots], stdout=output, check=True)
    subprocess.run(["lake", "env", "leanchecker", "--from-export", str(export)], check=True)
```

</details>

[project]: https://github.com/google-deepmind/formal-papers-2026/tree/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920
[license]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/LICENSE
[tree]: https://github.com/google-deepmind/formal-papers-2026/tree/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers
[lake]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/lakefile.toml
[lock]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/lake-manifest.json
[density]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/Defs.lean#L502
[attain]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/Defs.lean#L603
[limit]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/Defs.lean#L768
[finite-lower]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/LowerBound.lean#L357
[product]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/LowerBound.lean#L572
[lower]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/LowerBound.lean#L640
[upper]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/MainBound.lean#L497
[main]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/MainBound.lean#L547
[relative]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/MainBound.lean#L563
[single]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/SingletonCase.lean#L1181
[single-limit]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/SingletonCase.lean#L1187
[bose]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/FourierBlocking.lean#L316
[bose-vec]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/FourierBlocking.lean#L337
[coset]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/FourierBlocking.lean#L246
[support]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/FourierBlocking.lean#L367
[finite]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/MainBound.lean#L207
[nice]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/NiceExtensions.lean#L854
[family]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/NiceExtensions.lean#L882
[extensions]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/NiceExtensions.lean#L1043
[unequal]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/NiceExtensions.lean#L1133
[forced]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/ForcedBad.lean#L1014
[gowers]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/SingletonCase.lean#L207
[nice-count]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/NiceCount.lean#L724
[degenerate]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/SingletonCase.lean#L319
[labeled]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/SingletonCase.lean#L594
[sum]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/SingletonCase.lean#L735
[single-upper]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/SingletonCase.lean#L865
[single-lower]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/SingletonCase.lean#L1086
[proj-rank]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/LowerBound.lean#L190
[proj-count]: https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920/Papers/arxiv_2607_25920/LowerBound.lean#L259
