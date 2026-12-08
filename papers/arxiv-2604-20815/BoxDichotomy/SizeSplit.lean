import BoxDichotomy.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P]

theorem size_split (last : P) (n : P→ℕ) :
    (∑ i,∏j∈univ.erase i,n j) =
      n last*(∑ i : {x : P // x≠last},∏j∈univ.erase i,n j.val) + ∏i : {x : P // x≠last},n i.val := by
  classical
  let O := {x : P // x≠last}
  let f (i : P) := ∏ j∈univ.erase i,n j
  have term (i : O) : f i = n last*(∏ j∈univ.erase i, n j.val) := by
    let e : O ↪ P := Function.Embedding.subtype _
    have setEq : (univ.erase i).map e=(univ.erase (i:P)).erase last := by
      ext x
      simp only [mem_map,mem_erase,mem_univ,and_true]
      constructor
      · rintro ⟨v,d,rfl⟩; exact ⟨v.prop,fun eq=>d (Subtype.ext eq)⟩
      · rintro ⟨h,h'⟩; exact ⟨⟨x,h⟩,fun e=>h' (congrArg Subtype.val e),rfl⟩
    have mem : last∈univ.erase i.val := by simp [i.prop.symm]
    exact (mul_prod_erase (univ.erase i.val) n mem).symm.trans (by rw [←setEq,prod_map]; rfl)
  change (∑i,f i)=_
  rw [Fintype.sum_eq_add_sum_subtype_ne f last,add_comm]
  simp_rw [term]
  rw [←mul_sum]
  congr 1
  exact prod_subtype (univ.erase last) (by simp) n

theorem g_split (t : ℕ) (last : P) (n : P→ℕ) :
    g t n = n last * g t (fun i : {x : P // x≠last}=>n i.val) +
      t*(∏i : {x : P // x≠last},n i.val) := by
  classical
  letI : DecidableEq {x : P // x≠last} := Classical.decEq _
  unfold g
  rw [size_split last n]
  rw [Nat.mul_add,Nat.mul_left_comm]
  congr!
end
end BoxDichotomy
