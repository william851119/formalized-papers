import UniformWitnesses.ApproxEstimates
import UniformWitnesses.Modeling
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace UniformWitnesses
open Finset
open scoped Classical symmDiff
noncomputable section
def approximationScale (d : ℕ) :=
  1+2*modelBound d+2*(exceptionScale d+2*starScale d*(modelBound d+1))

namespace System
variable {V : Type*} [DecidableEq V] [Fintype V] {d s : ℕ} (M : System V d s)
local notation "n" => Fintype.card V

theorem modal_dominance {x : V} (modal : M.Modal x) (hs : 1≤s) (hd : 2*s≤d)
    (space : 2*(d+1)≤n) (top : (n-1).choose d≤M.F.card)
    (room : 2*starScale d*modelBound d + 4*starScale d*exceptionScale d≤n) :
    n^s ≤ 4*starScale d*(M.centered x).card := by
  have near : (n-1).choose d ≤ M.F.card+0*n^(d-1) := by simpa
  have small : 2*starScale d*(0+modelBound d)≤n := by simpa using (show 2*starScale d*modelBound d≤n by omega)
  have mass := M.claim2_8 hs hd space near small
  have exc : M.exceptions x≤exceptionScale d*n^(s-1) := by simpa using M.claim2_10 modal hs hd space near small
  have cut := Nat.mul_le_mul_right (n^(s-1)) (show 4*starScale d*exceptionScale d≤n by omega)
  rw [←pow_succ',show s-1+1=s by omega] at cut
  have le : (M.centered x).card≤M.B1.card := card_le_card (filter_subset ..)
  have sum : (M.centered x).card+M.exceptions x=M.B1.card := by unfold exceptions; omega
  rw [←sum] at mass
  have extra := Nat.mul_le_mul_left (4*starScale d) exc
  nlinarith only [mass,cut,extra]

theorem approximation_nat {k : ℕ} {x : V} (modal : M.Modal x)
    (hs : 1≤s) (hd : 2*s≤d) (space : 2*(d+1)≤n)
    (near : (n-1).choose d≤M.F.card+k*n^(d-1)) :
    (M.F ∆ star x d).card ≤ approximationScale d*(k+1)*n^(d-1) := by
  let A := starScale d
  let B := modelBound d
  let C := exceptionScale d+2*A*(B+1)
  have large := M.claim2_6 (by omega) (by omega)
  have outside := M.outside_count x (by omega)
  have diff := M.symmDiff_count x
  have ex : M.exceptions x*n^(d-s)≤C*(k+1)*n^(d-1) := by
    by_cases small : 2*A*(k+B)≤n
    · have count := M.claim2_10 modal hs hd space near small
      calc
        _ ≤ exceptionScale d*(k+1)*n^(s-1)*n^(d-s) := Nat.mul_le_mul_right _ count
        _ = exceptionScale d*(k+1)*n^(d-1) := by
          rw [mul_assoc,←pow_add,show s-1+(d-s)=d-1 by omega]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    · have bc : M.B1.card≤(n).choose s := by
        rw [← Finset.card_univ (α:=V),← Finset.card_powersetCard]
        exact card_le_card (fun D hD => mem_powersetCard_univ.mpr (M.b1_card hD))
      have cnt : M.exceptions x≤n^s := (Nat.sub_le ..).trans (bc.trans (Nat.choose_le_pow ..))
      have a : n≤2*A*(k+B) := by omega
      have b : k+B≤(B+1)*(k+1) := by nlinarith only [Nat.zero_le (B*k)]
      have c : n≤C*(k+1) := by
        apply a.trans
        calc
          _ ≤ 2*A*((B+1)*(k+1)) := Nat.mul_le_mul_left _ b
          _ = (2*A*(B+1))*(k+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
      calc
        _ ≤ n^s*n^(d-s) := Nat.mul_le_mul_right _ cnt
        _ = n*n^(d-1) := by rw [←pow_add,←pow_succ']; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_right _ c
  have bound : (M.F ∆ star x d).card ≤ (k+2*B+2*C*(k+1))*n^(d-1) := by
    dsimp only [B] at *
    nlinarith only [near,large,outside,diff,ex]
  refine bound.trans (Nat.mul_le_mul_right _ ?_)
  change k+2*B+2*C*(k+1) ≤ (1+2*B+2*C)*(k+1)
  nlinarith only [Nat.zero_le (B*k)]

end System

/-- Proposition 2.7. The constant depends only on d and the estimate holds for every K≥0. -/
theorem proposition2_7 {V : Type*} [DecidableEq V] [Fintype V] {d s : ℕ} {F : Finset (Finset V)}
    (hs : 1≤s) (hd : 2*s≤d) (space : 2*(d+1)≤Fintype.card V)
    (un : Uniform F (d+1)) (hw : UniformWitness F s) (K : ℝ) (hk : 0≤K)
    (near : ((Fintype.card V-1).choose d : ℝ)-K*(Fintype.card V:ℝ)^(d-1)≤F.card) :
    ∃ x : V, ((F ∆ star x d).card : ℝ)≤
      (2*approximationScale d:ℝ)*(K+1)*(Fintype.card V:ℝ)^(d-1) := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨M,hF⟩ := system_exists un hw
  obtain ⟨x,modal⟩ := M.exists_modal (by omega)
  let k := ⌈K⌉₊
  have ceil : K≤(k:ℝ) := Nat.le_ceil _
  have nd : (Fintype.card V-1).choose d≤M.F.card+k*(Fintype.card V)^(d-1) := by
    rw [hF]
    exact_mod_cast (show ((Fintype.card V-1).choose d:ℝ)≤F.card+(k:ℝ)*(Fintype.card V:ℝ)^(d-1) by
      have := mul_le_mul_of_nonneg_right ceil (show 0≤(Fintype.card V:ℝ)^(d-1) by positivity)
      linarith)
  have count := M.approximation_nat modal hs hd space nd
  rw [hF] at count
  have strict := Nat.ceil_lt_add_one hk
  have ck : (k:ℝ)+1≤2*(K+1) := by dsimp only [k]; linarith
  refine ⟨x,(show ((F ∆ star x d).card : ℝ)≤(approximationScale d:ℝ)*((k:ℝ)+1)*
    (Fintype.card V:ℝ)^(d-1) by exact_mod_cast count).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (approximationScale d:ℝ)*(2*(K+1)) := mul_le_mul_of_nonneg_left ck (by positivity)
    _ = _ := by ring

end
end UniformWitnesses
