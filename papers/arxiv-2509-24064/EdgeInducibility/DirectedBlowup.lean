import EdgeInducibility.DirectedPaths
import EdgeInducibility.IteratedBound

namespace EdgeInducibility.DAG
open Finset LocalGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

private theorem eq_by_mult {X : Type*} {A B : LocalGraph X} (h : ∀x y,A.mult x y=B.mult x y) : A=B := by
  cases A
  cases B
  simpa using funext (fun x=>funext (h x))

def three : DAG (Fin 3) := ⟨fun i j=>i.val+1=j.val,
  no_cycle_of_order Fin.val (fun i j (h : i.val+1=j.val)=>by omega)⟩

theorem three_localize : three.localize=pathThree := by
  apply eq_by_mult
  rintro ⟨x,i⟩ ⟨y,j⟩
  fin_cases x <;> fin_cases y <;> cases i <;> cases j <;> norm_num [three,localize,pathThree,Fin.ext_iff]

/-- Replace each vertex of the ordinary directed path by the same DAG. -/
def grow (D : DAG V) : DAG (Fin 3 × V) where
  edge x y := if x.1=y.1 then D.edge x.2 y.2 else three.edge x.1 y.1
  acyclic := by
    obtain ⟨r,up⟩ := exists_directed_order D.acyclic
    let width := 1+∑v,r v
    have small (v) : r v<width := by
      have := single_le_sum (f:=fun z=>r z) (fun _ _=>Nat.zero_le _) (mem_univ v)
      dsimp [width]
      omega
    apply no_cycle_of_order (fun x=>width*x.1.val+r x.2)
    rintro ⟨i,x⟩ ⟨j,y⟩ edge
    by_cases h : i=j
    · subst j
      exact Nat.add_lt_add_left (up _ _ (by simpa using edge)) _
    · have ord : i.val+1=j.val := by simpa only [if_neg h,three] using edge
      change width*i.val+r x<width*j.val+r y
      rw [←ord,Nat.mul_succ]
      have := small x
      omega

theorem grow_graph (D : DAG V) : D.grow.localize=pathThree.lexProduct D.localize (fun _=>Equiv.refl _) := by
  rw [←three_localize]
  apply eq_by_mult
  rintro ⟨⟨a,x⟩,i⟩ ⟨⟨b,y⟩,j⟩
  by_cases h : a=b
  · subst b
    simp [localize,grow,lexProduct,substitute,clone]
  · simp [localize,grow,lexProduct,substitute,clone,h,Ne.symm h]

theorem grow_count (D : DAG V) : (Fintype.card V)^3+3*D.pathSets.card ≤ D.grow.pathSets.card := by
  rw [←D.local_paths,←D.grow.local_paths,D.grow_graph]
  exact_mod_cast lex_copies pathThree D.localize (fun _=>Equiv.refl _) (by decide)

theorem iterated_recurrence (n : ℕ) : n^3+3*extremum n≤extremum (3*n) := by
  obtain ⟨D,eq⟩ := attained n
  have step := D.grow_count.trans D.grow.count_le_extremum
  simpa only [Fintype.card_prod,Fintype.card_fin,eq] using step

/-- The lower construction in Appendix A uses genuine DAGs at each level. -/
theorem density_lower : (1:ℝ)/4 ≤ DAG.inducibility := by
  have h := recurrence_density 3 3 1 extremum extremum_le (by decide) (by norm_num)
    (fun n=>by simpa only [one_mul] using iterated_recurrence n)
  norm_num [Nat.factorial] at h
  exact h
end
end EdgeInducibility.DAG
