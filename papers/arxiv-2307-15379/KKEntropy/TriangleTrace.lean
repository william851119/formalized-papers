import KKEntropy.OrderingSum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Basic

namespace KKEntropy.WeightedGraph
open Finset Matrix
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def rootMatrix (w : Finset V → ℕ) : Matrix V V ℝ :=
  fun i j => if i=j then 0 else Real.sqrt (w {i,j})

omit [Fintype V] in
theorem symmetric (w : Finset V → ℕ) (i j : V) : rootMatrix w i j=rootMatrix w j i := by
  by_cases eq : i=j
  · subst j; rfl
  · simp [rootMatrix,eq,Ne.symm eq,pair_comm]

omit [DecidableEq V] in
private theorem sum_two (f : V → V → ℝ) :
    (∑ w : Fin 2 → V, f (w 0) (w 1))=∑ i,∑ j,f i j := by
  simpa [Fintype.sum_prod_type] using (finTwoArrowEquiv V).sum_comp (fun p => f p.1 p.2)

omit [DecidableEq V] in
private theorem sum_three (f : V → V → V → ℝ) :
    (∑ w : Fin 3 → V, f (w 0) (w 1) (w 2))=∑ i,∑ j,∑ k, f i j k := by
  let E := (Fin.consEquiv (fun _ : Fin 3 => V)).symm
  calc
    _ = ∑ p : V × (Fin 2 → V), f p.1 (p.2 0) (p.2 1) :=
      E.sum_comp (fun p => f p.1 (p.2 0) (p.2 1))
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [sum_two]

omit [Fintype V] [DecidableEq V] in
private theorem bag_two (u : Fin 2→V) : bag u=u 0 ::ₘ u 1 ::ₘ 0 := by
  simp [bag,List.ofFn_succ]
  rfl
omit [Fintype V] [DecidableEq V] in
private theorem bag_three (u : Fin 3→V) : bag u=u 0 ::ₘ u 1 ::ₘ u 2 ::ₘ 0 := by
  simp [bag,List.ofFn_succ]
  rfl

/-- The squared trace counts every undirected edge weight twice. -/
theorem trace_square (w : Finset V → ℕ) :
    ((rootMatrix w)^2).trace=2*∑ S∈(univ : Finset V).powersetCard 2,(w S:ℝ) := by
  let M := rootMatrix w
  have h := Distinct.sum_orderings 2 (fun u : Fin 2→V => M (u 0) (u 1)*M (u 1) (u 0))
    (fun S => (w S:ℝ)) (by
      intro u good
      have ne : u 0≠u 1 := by simpa [bag_two,Multiset.nodup_cons] using good
      rw [show M (u 1) (u 0)=M (u 0) (u 1) from symmetric ..,←pow_two]
      simp [M,rootMatrix,ne,Distinct.support,bag_two]) (by
      intro u bad
      have eq : u 0=u 1 := by simpa [bag_two,Multiset.nodup_cons] using bad
      simp [eq,M,rootMatrix])
  rw [sum_two (fun i j => M i j*M j i)] at h
  simpa only [pow_two,trace,Matrix.diag,Matrix.mul_apply,show (Nat.factorial 2:ℝ)=2 by norm_num [Nat.factorial]] using h

omit [Fintype V] in
private theorem triangle_erasures {i j k : V} (a : i≠j) (b : j≠k) (c : i≠k)
    (w : Finset V → ℕ) :
    rootMatrix w i j * rootMatrix w j k * rootMatrix w k i =
      ∏ v∈({i,j,k}:Finset V), Real.sqrt (w (({i,j,k}:Finset V).erase v)) := by
  have ei : ({i,j,k}:Finset V).erase i={j,k} := erase_insert (by simp [a,c])
  have ej : ({i,j,k}:Finset V).erase j={i,k} := by rw [erase_insert_of_ne a,erase_insert (by simp [b])]
  have ek : ({i,j,k}:Finset V).erase k={i,j} := by rw [erase_insert_of_ne c,erase_insert_of_ne b]; simp
  rw [prod_insert (by simp [a,c]),prod_insert (by simp [b]),prod_singleton,ei,ej,ek]
  simp only [rootMatrix,if_neg a,if_neg b,if_neg c.symm]
  rw [pair_comm k i]
  ring

/-- The cubic trace counts each triangle in its six vertex orders. -/
theorem trace_cube (w : Finset V → ℕ) :
    ((rootMatrix w)^3).trace=
      6*∑ S∈(univ : Finset V).powersetCard 3,∏ v∈S, Real.sqrt (w (S.erase v)) := by
  let M := rootMatrix w
  let h (i j k : V) := M i j * M j k * M k i
  have eq := Distinct.sum_orderings 3 (fun u : Fin 3→V => h (u 0) (u 1) (u 2))
    (fun S => ∏ v∈S,Real.sqrt (w (S.erase v))) (by
      intro u good
      have ns : (u 0≠u 1 ∧ u 0≠u 2) ∧ u 1≠u 2 := by
        simpa [bag_three,Multiset.nodup_cons] using good
      simpa only [Distinct.support,bag_three,Multiset.toFinset_cons,Multiset.toFinset_zero,
        insert_empty_eq] using triangle_erasures ns.1.1 ns.2 ns.1.2 w) (by
      intro u bad
      by_cases a : u 0=u 1
      · simp [h,M,rootMatrix,a]
      by_cases b : u 1=u 2
      · simp [h,M,rootMatrix,b]
      by_cases c : u 0=u 2
      · simp [h,M,rootMatrix,c]
      exact (bad (by simp [bag_three,Multiset.nodup_cons,a,b,c])).elim)
  rw [sum_three] at eq
  calc
    _ = ∑ i,∑ k,∑ j, h i j k := by
      rw [show (3:ℕ)=2+1 by decide,pow_succ,pow_two]
      simp only [trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul,h,M]
    _ = ∑ i,∑ j,∑ k, h i j k := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by norm_num [Nat.factorial] at eq; exact eq

end
end KKEntropy.WeightedGraph
