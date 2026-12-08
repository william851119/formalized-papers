import BoxDichotomy.OriginConstruction
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
variable {D P : Type*} [Fintype D] [Fintype P]

/-- If a part cannot contain t distinct labels, the complete intersection
hypergraph is admissible and realizes the full Cartesian product. -/
theorem z_eq_product_of_small (F : P→Finset D) (n : P→ℕ) {t : ℕ} (small : ∃i,n i<t) :
    z F n t=∏i,n i := by
  apply le_antisymm
  · exact z_le (fun B _ _=>by simpa using edgeCount_le B)
  let B : Family D (fun i=>Fin (n i)) := fun i _=>atPoint (F i) 0
  have all (v : ∀i,Fin (n i)) : Edge B v := by
    refine ⟨fun _=>0,fun i j=>?_⟩
    by_cases h : j∈F i <;> simp [B,atPoint,h]
  have free : Free B t := by
    rintro ⟨S,card,-⟩
    obtain ⟨i,short⟩ := small
    have bad := card_le_univ (S i)
    simp only [card,Fintype.card_fin] at bad
    omega
  have count := le_z B (fun i _=>atPoint_dir (F i) 0) free
  simpa [edgeCount,all,Fintype.card_pi] using count

/-- The size-dependent estimate is sharp up to a factor 2r whenever each
part can supply the t−1 boxes in the origin construction. -/
theorem unbalanced_lower [Nonempty D] [Nontrivial P] (F : P→Finset D) (n : P→ℕ)
    {t : ℕ} (ht : 2≤t) (fit : ∀ i,t-1≤n i) :
    g t n≤2*Fintype.card P*z F n t := by
  have each (i : P) : t*(∏j∈univ.erase i,n j)≤2*z F n t := by
    obtain ⟨j,ne⟩ := exists_ne i
    have lower := origin_lower F n i j ne.symm (by omega : 0<t) (fit i)
    calc _ ≤ (2*(t-1))*(∏j∈univ.erase i,n j) := Nat.mul_le_mul_right _ (by omega)
         _ = 2*((t-1)*(∏j∈univ.erase i,n j)) := by rw [Nat.mul_assoc]
         _ ≤ _ := Nat.mul_le_mul_left 2 lower
  rw [g,mul_sum]
  calc _ ≤ ∑ _i : P,2*z F n t := sum_le_sum (fun i _=>each i)
       _ = _ := by simp [mul_left_comm,mul_assoc]

/-- The product cap gives a uniform sharpness statement even when t exceeds
some part size. The paper's noncoherent upper bound is tight in this capped form. -/
theorem unbalanced_lower_capped [Nonempty D] [Nontrivial P] (F : P→Finset D) (n : P→ℕ)
    {t : ℕ} (ht : 2≤t) :
    min (g t n) (2*Fintype.card P*(∏i,n i))≤2*Fintype.card P*z F n t := by
  by_cases small : ∃i,n i<t
  · rw [z_eq_product_of_small F n small]
    exact min_le_right ..
  · exact (min_le_left ..).trans (unbalanced_lower F n ht (fun i=>by by_contra h; exact small ⟨i,by omega⟩))

end
end BoxDichotomy
