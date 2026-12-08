# External proof audit for *The Nikodym Set problem over finite fields*

**Checked December 8, 2026.** The registered solution proves the upper bound in Theorem 1.1 of arXiv:2612.02415v1. Its two registered lower bounds assume the strong Nikodym condition. An independently checked deduction from a more general lemma in the same revision gives the lower bound for every weak Nikodym set, as stated in the paper. [Theorem 1.1, p. 2](https://arxiv.org/pdf/2612.02415v1#page=2) · [Palomar registration](https://palomar-registry.org/entry?id=PALOMAR-2026-09-06-000002&version=1) · [Audited revision](https://github.com/ShengtongZhang-alt/Nikodym/tree/0cd3550000630f4653fac67db43c2d264a0ca426)

## Correspondence with Theorem 1.1

Write $q$ for the order of the finite field and $d\ge 2$ for the dimension. A weak Nikodym set $N$ supplies a line through each point **outside** $N$ whose other points belong to $N$. The strong condition supplies such a line through **every** ambient point. [Paper definitions, p. 1](https://arxiv.org/pdf/2612.02415v1#page=1) · [Lean definition](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Definition.lean#L25)

| Registered declaration | Verified statement |
| --- | --- |
| [`Nikodym.card_compl_pow_mul_card_le`](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Main.lean#L44) | With $B$ the complement of a strong set, $m=2^{d-1}$ and $C_d=8d^2+1$, the inequality is $\lvert B\rvert^m q\le C_d^m q^{dm}$. It holds over every finite field. |
| [`Nikodym.card_ge_pow_sub`](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Main.lean#L51) | Taking the positive $m$-th root gives $\lvert N\rvert\ge q^d-C_d q^{d-2^{1-d}}$ for strong sets. |
| [`Nikodym.exists_isNikodym_card_le`](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Main.lean#L60) | For every $\varepsilon>0$ and every sufficiently large prime $q$, there is a strong set with $\lvert N\rvert\le q^d-q^{d-2^{1-d}-\varepsilon}$. This is the second assertion of Theorem 1.1. |

For the weak lower bound, let $B=\mathbb F_q^d\setminus N$. For each $x\in B$, choose the line supplied by the weak condition. It meets $B$ only at $x$, since every other point on it belongs to $N$. These choices give exactly the private lines required by the upstream carrier theorem. Using the zero ideal as carrier gives ambient dimension $d$ and degree one. The resulting integer estimate on $\lvert B\rvert$ gives the claimed bound with $C_d=8d^2+1$ after taking the positive $2^{d-1}$-st root. The two new declarations are `NikodymAudit.weak_integer` and `NikodymAudit.published_weak_lower`. [Upstream carrier theorem](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/CarrierBound.lean#L96) · [Upstream algebraic inputs](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Assembly.lean#L101)

The two proof strategies are also visible in the solution. For the lower bound on $\lvert N\rvert$, polynomial cuts reduce the dimension of a variety carrying the private lines, with its degree controlling the induction. For the upper bound on $\lvert N\rvert$, the construction uses a multiquadratic field, counts a product of trace and quadratic fibers, and proves that the complement satisfies the strong line condition. [Paper, §2](https://arxiv.org/html/2612.02415v1#S2) · [Carrier induction](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/CarrierBound.lean#L96) · [Paper, §3](https://arxiv.org/html/2612.02415v1#S3) · [Counting and line construction](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean) · [Prime-field assembly](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Main.lean#L59)

## Build and axiom checks

The exact checkout built with Lean `4.33.0-rc1` and mathlib `79d0395a1825a6264ad5d269e35e60537518955e`. The transitive axiom scan covered all 1,478 declarations owned by the 64 repository modules imported by `Solution`, including generated declarations. Every dependency on an axiom belonged to the set `propext`, `Classical.choice`, `Quot.sound`. The three deliberate placeholders in `Challenge.lean` belong to the registration template. The import tree for `Solution` excludes that template. [Pinned manifest](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/lake-manifest.json) · [Registration targets](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/comparator.json) · [Solution](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Solution.lean) · [Challenge](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Challenge.lean)

A separate kernel check loaded the solution and the audit declarations, selected their 1,491 local entries, and replayed them against an environment initialized with the pinned Mathlib and Lean. The check confirmed that this initial environment contained none of the selected names. The replay passed. All five named results use exactly the three axioms listed above. [Lean’s kernel replay implementation](https://github.com/leanprover/lean4/blob/62eed1db4d67327ec8120be05f1a1b0847d74561/src/Lean/Replay.lean)

## Reproduction

Clone the registered repository, check out its pinned revision and build the solution with its toolchain and manifest.

```sh
git clone https://github.com/ShengtongZhang-alt/Nikodym.git
cd Nikodym
git checkout --detach 0cd3550000630f4653fac67db43c2d264a0ca426
lake exe cache get
lake build Solution
```

Save the four source blocks below with their displayed filenames in the checkout root and run these commands. The first command checks all locally owned declarations. The third command checks the theorem types and transitive axioms of the three registered results and both weak-set results. The last command replays the local declarations.

```sh
lake env lean AllLocal.lean
lake env lean -o .lake/build/lib/lean/PaperWeak.olean PaperWeak.lean
lake env lean -o .lake/build/lib/lean/Audit.olean Audit.lean
lake env lean --run LocalKernel.lean
```

The external proof revision carries the Apache License 2.0. [Upstream license](https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/LICENSE)

<details>
<summary>PaperWeak.lean</summary>

```lean
import Nikodym.LowerBound.Algebra.Assembly
import Nikodym.LowerBound.CarrierBound

/-! Independent comparison at the external revision. The registered lower-bound
statements quantify over strong sets. Its general carrier theorem also applies
to the complement of a weak set, as in the published theorem. -/

namespace NikodymAudit
open Finset Nikodym Nikodym.LowerBound
noncomputable section

def Weak {K : Type*} [Field K] {d : ℕ} (N : Finset (Fin d → K)) :=
  ∀ x, x∉N → ∃ v : Fin d→K, v≠0 ∧ ∀ t : K, t≠0 → x+t • v∈N

theorem weak_integer {K : Type*} [Field K] [Fintype K] {d : ℕ} (hd : 2≤d)
    (N : Finset (Fin d → K)) (weak : Weak N) :
    ((Fintype.card K)^d - N.card)^(2^(d-1)) * (Fintype.card K) ≤
      (8*d^2+1)^(2^(d-1))*(Fintype.card K)^(d*2^(d-1)) := by
  classical
  let B := (univ : Finset (Fin d→K)) \ N
  have choose_dir (x : B) := weak x.val (mem_sdiff.mp x.prop).2
  choose direction nonzero line using choose_dir
  let privateLines : PrivateFamily K d B := {
    b := Subtype.val
    v := direction
    v_ne_zero := nonzero
    anchor_private := by
      intro x y t reaches
      by_cases nt : t=0
      · exact Subtype.ext (by simpa [nt] using reaches)
      · exact ((mem_sdiff.mp y.prop).2 (reaches ▸ line x t nt)).elim }
  have h := PrivateFamily.carrier_bound (algebraInterface K d) hd (k:=d) (by omega)
    privateLines (I:=⊥) Ideal.isPrime_bot quotDim_bot (fun _=>bot_le)
  simpa only [B,degree_bot,mul_one,Fintype.card_coe,card_univ_sdiff,Fintype.card_fun,
    Fintype.card_fin] using h

private theorem power_root_bound {q C x d m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (bound : x^m*q≤C^m*q^(d*m)) :
    (x:ℝ)≤C*(q:ℝ)^((d:ℝ)-1/m) := by
  have qpos : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have mpos : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  apply le_of_pow_le_pow_left₀ hm.ne' (by positivity) (n:=m)
  have exponent : ((d:ℝ)-1/(m:ℝ))*(m:ℝ)=(d*m:ℕ)-1 := by
    push_cast
    field_simp
  rw [mul_pow, ←Real.rpow_natCast ((q:ℝ)^_), ←Real.rpow_mul qpos.le, exponent,
    Real.rpow_sub qpos,Real.rpow_natCast,Real.rpow_one,mul_div_assoc',le_div_iff₀ qpos]
  exact_mod_cast bound

theorem published_weak_lower {K : Type*} [Field K] [Fintype K] {d : ℕ} (hd : 2≤d)
    (N : Finset (Fin d → K)) (weak : Weak N) :
    (Fintype.card K:ℝ)^d-(8*d^2+1)*(Fintype.card K:ℝ)^((d:ℝ)-2^(1-(d:ℝ)))≤N.card := by
  have h := power_root_bound (Fintype.card_pos (α:=K)) (show 0<2^(d-1) by positivity) (weak_integer hd N weak)
  have count : N.card≤(Fintype.card K)^d := by simpa using card_le_univ N
  have correction : (2:ℝ)^(1-(d:ℝ))=1/((2^(d-1):ℕ):ℝ) := by
    rw [show 1-(d:ℝ)=-((d-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1≤d)]; push_cast; ring,
      Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div]
    norm_cast
  rw [correction]
  push_cast [Nat.cast_sub count] at h
  push_cast
  linarith

end
end NikodymAudit
```

</details>

<details>
<summary>AllLocal.lean</summary>

```lean
import Solution
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let mut counts : Std.HashMap Name Nat := {}
  let mut signatures : Std.HashMap String Nat := {}
  let mut localCount : Nat := 0
  for m in env.header.moduleNames do
    if m == `Challenge then throwError "Challenge entered the solution import closure"
    if (`Nikodym).isPrefixOf m || m == `Solution then
      counts := counts.insert m 0
  for (n, _) in env.constants.toList do
    let some ix := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[ix.toNat]!
    unless counts.contains m do continue
    let axs ← collectAxioms n
    for a in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError m!"Forbidden transitive axiom {a} for {n} in {m}"
    let s := toString axs
    signatures := signatures.insert s (signatures.getD s 0 + 1)
    counts := counts.insert m (counts.getD m 0 + 1)
    localCount := localCount + 1
  unless counts.contains `Nikodym.Main && counts.contains `Solution && counts.size == 64 && localCount != 0 do
    throwError "Empty or incomplete solution scan"
  for (m, k) in counts.toList do logInfo m!"module {m}: {k} declarations"
  for (s, k) in signatures.toList do logInfo m!"axioms {s}: {k} declarations"
  logInfo m!"Checked {localCount} declarations in {counts.size} actual solution modules."
```

</details>

<details>
<summary>Audit.lean</summary>

```lean
import Solution
import PaperWeak
import Lean

example {K : Type*} [Field K] [Fintype K] {d : ℕ} (N : Finset (Fin d → K)) :
    Nikodym.IsNikodym N ↔ ∀ x, ∃ v : Fin d → K, v ≠ 0 ∧ ∀ t : K, t ≠ 0 → x + t • v ∈ N := Iff.rfl

example {K : Type*} [Field K] [Fintype K] {d : ℕ} (hd : 2 ≤ d) (N : Finset (Fin d → K))
    (hN : Nikodym.IsNikodym N) :
    (Fintype.card K ^ d - N.card) ^ (2 ^ (d - 1)) * Fintype.card K ≤
      (8 * d ^ 2 + 1) ^ (2 ^ (d - 1)) * Fintype.card K ^ (d * 2 ^ (d - 1)) :=
  Nikodym.card_compl_pow_mul_card_le hd N hN

example {K : Type*} [Field K] [Fintype K] {d : ℕ} (hd : 2 ≤ d) (N : Finset (Fin d → K))
    (hN : Nikodym.IsNikodym N) :
    (Fintype.card K : ℝ)^d - (8*d^2+1)*(Fintype.card K : ℝ)^((d:ℝ)-2^(1-(d:ℝ))) ≤ N.card :=
  Nikodym.card_ge_pow_sub hd N hN

example {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (positive : 0 < ε) :
    ∃ Q : ℕ, ∀ (K : Type) [Field K] [Fintype K], (Fintype.card K).Prime → Q ≤ Fintype.card K →
      ∃ N : Finset (Fin d → K), Nikodym.IsNikodym N ∧ (N.card : ℝ) ≤
        (Fintype.card K : ℝ)^d - (Fintype.card K : ℝ)^((d:ℝ)-2^(1-(d:ℝ))-ε) :=
  Nikodym.exists_isNikodym_card_le hd positive

open Lean in
run_cmd do
  let theorems := [`Nikodym.card_compl_pow_mul_card_le, `Nikodym.card_ge_pow_sub,
    `Nikodym.exists_isNikodym_card_le, `NikodymAudit.weak_integer, `NikodymAudit.published_weak_lower]
  for n in theorems do
    let ax ← collectAxioms n
    logInfo m!"{n}: {ax}"
    for a in ax do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError m!"Unexpected axiom {a} in {n}"
```

</details>

<details>
<summary>LocalKernel.lean</summary>

```lean
import Lean.Replay

open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{module := `Audit}] {} fun input => do
    let mut selected : Std.HashMap Name ConstantInfo := {}
    let mut modules : Std.HashSet Name := {}
    for (n, ci) in input.constants.toList do
      let some ix := input.getModuleIdxFor? n | continue
      let m := input.header.moduleNames[ix.toNat]!
      if (`Nikodym).isPrefixOf m || [`Solution, `PaperWeak, `Audit].contains m then
        selected := selected.insert n ci
        modules := modules.insert m
    -- The import-only entry point has no declarations of its own.
    unless input.header.moduleNames.contains `Solution && !input.header.moduleNames.contains `Challenge do
      throw <| IO.userError "Incorrect solution import closure"
    IO.println s!"Replaying {selected.size} local and comparison declarations from {modules.size} nonempty modules"
    withImportModules #[{module := `Mathlib}, {module := `Lean}] {} fun baseline => do
      for n in selected.keys do
        if baseline.contains n then throw <| IO.userError s!"Local constant {n} already in baseline"
      discard <| baseline.replay selected
      IO.println "Local declaration kernel replay passed"
```

</details>
