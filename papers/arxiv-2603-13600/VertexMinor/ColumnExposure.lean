import VertexMinor.SubspaceProbability
import EvenDegeneracy.Random.IndependentBlocks

namespace VertexMinor.Bipartite
open EvenDegeneracy.Random Finset Submodule Module CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => I→Bit

def columnSpan {n : ℕ} (A : Fin n→V) := span Bit (Set.range A)

omit [Fintype I] [DecidableEq I] in
private theorem columnSpan_cons {n : ℕ} (A : Fin n→V) (z : V) :
    columnSpan (Fin.cons z A) = columnSpan A ⊔ span Bit {z} := by
  rw [columnSpan,Fin.range_cons,span_insert,sup_comm]
  rfl

/-- Count dependent columns revealed before the exposed span first exceeds the threshold. -/
def dependentUntil (γ : ℕ) : {n : ℕ} → (Fin n→V) → ℕ
  | 0,_ => 0
  | n+1,A => let tail := fun i:Fin n=> A i.succ
             dependentUntil γ tail + if A 0∈columnSpan tail ∧ finrank Bit (columnSpan tail)≤γ then 1 else 0

omit [DecidableEq I] in
theorem stopped_certificate {γ n : ℕ} (A : Fin n→V) (bad : finrank Bit (columnSpan A)≤γ) :
    n≤finrank Bit (columnSpan A)+dependentUntil γ A := by
  induction n with
  | zero => omega
  | succ n ih =>
    let T := fun i : Fin n => A i.succ
    have eq : A=Fin.cons (A 0) T := (Fin.cons_self_tail A).symm
    have big : columnSpan A=columnSpan T⊔span Bit {A 0} := by conv_lhs=>rw [eq,columnSpan_cons]
    have mono := Submodule.finrank_mono (show columnSpan T ≤ columnSpan A by rw [big]; exact le_sup_left)
    have small := mono.trans bad
    have prev := ih T small
    change _≤_+(dependentUntil γ T + if A 0∈columnSpan T ∧ finrank Bit (columnSpan T)≤γ then 1 else 0)
    by_cases yes : A 0∈columnSpan T
    · rw [if_pos ⟨yes,small⟩]; omega
    · rw [if_neg (fun h=>yes h.1),big,Submodule.finrank_sup_span_singleton yes]
      omega

private theorem expect_cons {X : Type*} [Fintype X] (P : Law X) (n : ℕ) (f : (Fin (n+1)→X)→ℝ) :
    (∑x,(independentBlocks (fun _:Fin (n+1)=>P)).mass x*f x) =
      ∑y,(independentBlocks (fun _:Fin n=>P)).mass y*∑z,P.mass z*f (Fin.cons z y) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1)=>X)) (fun x=>(independentBlocks _).mass x*f x),
    Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  change (∏j,P.mass ((Fin.cons (α:=fun _ : Fin (n+1)=>X) z y) j))*_=_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,independentBlocks]
  change (P.mass z * ∏j,P.mass (y j))*f (Fin.cons z y)=_
  ring

omit [Fintype I] [DecidableEq I] in
private theorem dependent_cons {n γ : ℕ} (z : V) (A : Fin n→V) :
    dependentUntil γ (Fin.cons (α:=fun _ : Fin (n+1)=>V) z A) = dependentUntil γ A + if z∈columnSpan A ∧ finrank Bit (columnSpan A)≤γ then 1 else 0 := by
  rfl

theorem dependent_expectation {p : ℝ} (hp : 0≤p) (hq : p≤1) (n γ : ℕ) :
    let P := iidBits p hp hq I
    (∑ A,(independentBlocks (fun _:Fin n=>P)).mass A*(dependentUntil γ A:ℝ)) ≤
      n*(1-pStar p)^(Fintype.card I-γ) := by
  intro P
  induction n with
  | zero => simp [dependentUntil]
  | succ n ih =>
    let w := (1-pStar p)^(Fintype.card I-γ)
    let Q := independentBlocks (fun _:Fin n=>P)
    have base : 0≤1-pStar p := by dsimp [pStar]; linarith [min_le_left p (1-p)]
    have le1 : 1-pStar p≤1 := by have h : 0≤pStar p := le_min hp (by linarith); linarith
    have cond (A : Fin n→V) :
        (∑z,P.mass z * (dependentUntil γ (Fin.cons z A):ℝ)) ≤ (dependentUntil γ A:ℝ)+w := by
      simp only [dependent_cons,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
        mul_add,sum_add_distrib,←sum_mul,P.total,one_mul]
      apply add_le_add_right
      by_cases small : finrank Bit (columnSpan A)≤γ
      · simp only [small,and_true,mul_ite,mul_one,mul_zero]
        apply (subspace_probability hp hq (columnSpan A)).trans
        exact pow_le_pow_of_le_one base le1 (by omega)
      · simpa [small] using pow_nonneg base (Fintype.card I-γ)
    rw [expect_cons]
    calc
      _ ≤ ∑A,Q.mass A*((dependentUntil γ A:ℝ)+w) := sum_le_sum fun A _=>mul_le_mul_of_nonneg_left (cond A) (Q.nonneg A)
      _ = (∑A,Q.mass A*(dependentUntil γ A:ℝ))+w := by rw [←one_mul w,←Q.total]; simp only [mul_add,sum_add_distrib,←sum_mul,Q.total,one_mul]
      _ ≤ _ := by push_cast; dsimp only [Q,w]; linarith

end
end VertexMinor.Bipartite
