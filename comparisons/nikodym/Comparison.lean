import Spread.Conjecture
import Nikodym.LowerConstruction
import Mathlib.Data.Nat.Prime.Infinite

/-! Consequence of the Chao–Hunter–Pohoata–Yu–Zhang prime-field construction
for Chao–Yu Conjecture 1.1. All geometric witnesses are transported explicitly. -/

namespace NikodymComparison
open Filter
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

private theorem witness_agrees (S : Set (Nikodym.Point F d)) (x : Nikodym.Point F d) :
    (∃ L : Nikodym.Line F d, x ∈ L.val ∧ ∀ y ∈ L.val, y ≠ x → y ∈ S) ↔
      ∃ l : Spread.Line F d, Spread.WitnessFor S.toFinset x l := by
  constructor
  · rintro ⟨L,hx,others⟩
    obtain ⟨p,v,nv,range⟩ := L.property
    let l : Spread.Line F d := ⟨p,v,nv⟩
    have mem (y : Nikodym.Point F d) : y∈L.val ↔ y∈Spread.linePoints l := by
      rw [range,Set.mem_range,Spread.mem_linePoints]
      rfl
    refine ⟨l,(mem x).mp hx,?_⟩
    intro y hy
    obtain ⟨ne,hl⟩ := Finset.mem_erase.mp hy
    exact Set.mem_toFinset.mpr (others y ((mem y).mpr hl) ne)
  · rintro ⟨l,hx,others⟩
    let L : Nikodym.Line F d := ⟨Set.range l.atParam,⟨l.origin,l.direction,l.nonzero,rfl⟩⟩
    have mem (y : Nikodym.Point F d) : y∈L.val ↔ y∈Spread.linePoints l := (Spread.mem_linePoints l y).symm
    refine ⟨L,(mem x).mpr hx,?_⟩
    exact fun y hy ne ↦ Set.mem_toFinset.mp (others (Finset.mem_erase.mpr ⟨ne,(mem y).mp hy⟩))

theorem strong_agrees (S : Set (Nikodym.Point F d)) :
    Nikodym.IsNikodym S ↔ Spread.IsNikodym S.toFinset :=
  forall_congr' (witness_agrees S)

theorem weak_agrees (S : Set (Nikodym.Point F d)) :
    Nikodym.IsWeakNikodym S ↔ Spread.IsWeakNikodym S.toFinset := by
  constructor
  · exact fun h x hx ↦ (witness_agrees S x).mp (h x (fun hS ↦ hx (Set.mem_toFinset.mpr hS)))
  · exact fun h x hx ↦ (witness_agrees S x).mpr (h x (fun hS ↦ hx (Set.mem_toFinset.mp hS)))

private theorem dimension_lt_pow (k : ℕ) (hk : 2≤k) : k+1<2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

/-- For each fixed d≥3 and each proposed C, all sufficiently large primes admit
a strong Nikodym set violating the bound in Conjecture 1.1. -/
theorem prime_counterexamples (d : ℕ) (hd : 3≤d) (C : ℝ) :
    ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q≤q →
      ∃ N : Finset (Fin d → ZMod q), Spread.IsNikodym N ∧
        (N.card:ℝ) < (q:ℝ)^d-C*(q:ℝ)^((d:ℝ)-1/(d:ℝ)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
  have hk : 2≤k := by omega
  have gap : (1/2:ℝ)^k < 1/((k+1:ℕ):ℝ) := by
    rw [one_div_pow]
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast dimension_lt_pow k hk
  let ε := (1/((k+1:ℕ):ℝ)-(1/2:ℝ)^k)/2
  let a := ((k+1:ℕ):ℝ)-1/((k+1:ℕ):ℝ)
  have pos : 0<ε := half_pos (sub_pos.mpr gap)
  obtain ⟨Q,_,construct⟩ := Nikodym.nikodym_construction k (by omega) ε pos
  have grow : Tendsto (fun q : ℕ ↦ (q:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨R,big⟩ := tendsto_atTop_atTop.mp grow (C+1)
  refine ⟨max Q R,?_⟩
  intro q prime large
  have qp : 0<(q:ℝ) := by exact_mod_cast prime.out.pos
  obtain ⟨S,hS,small⟩ := construct q ((le_max_left _ _).trans large)
  have pow : (q:ℝ)^((k:ℝ)+1-(1/2:ℝ)^k-ε)=(q:ℝ)^ε*(q:ℝ)^a := by
    rw [← Real.rpow_add qp]
    congr 1
    dsimp [ε,a]
    push_cast
    ring
  rw [pow] at small
  have grow' := big q ((le_max_right _ _).trans large)
  have cg : C<(q:ℝ)^ε := by linarith
  have strict := mul_lt_mul_of_pos_right cg (Real.rpow_pos_of_pos qp a)
  refine ⟨S.toFinset,(strong_agrees S).mp hS,?_⟩
  rw [← Set.ncard_eq_toFinset_card']
  change (S.ncard:ℝ) < (q:ℝ)^(k+1)-C*(q:ℝ)^a
  linarith

/-- The unrestricted conjecture of arXiv:2601.20851v2, with its original
definition of weak Nikodym sets, is false. -/
theorem refute_conjecture_one_one : ¬ Spread.conjecture_one_one := by
  intro proposed
  obtain ⟨C,_,bound⟩ := proposed 3 (by decide)
  obtain ⟨Q,examples⟩ := prime_counterexamples 3 (by decide) C
  obtain ⟨q,hq,prime⟩ := Nat.exists_infinite_primes Q
  letI : Fact q.Prime := ⟨prime⟩
  obtain ⟨N,strong,violates⟩ := examples q hq
  have estimate := bound (ZMod q) N strong.weak
  rw [ZMod.card] at estimate
  exact (not_lt_of_ge estimate) violates

end
end NikodymComparison
