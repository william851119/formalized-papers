import Oddtown.Normalize
import Oddtown.SharpDefinitions

namespace Oddtown
open Matrix Finset Module Submodule
open scoped Classical
noncomputable section

/-- Delete repeated columns after choosing a pivot basis of the full
incidence row space. The basis size is still the original rank and the
number of retained columns is exactly the number of incidence patterns. -/
theorem normalize_incidence {n p : ℕ} [Fact p.Prime] (G : Finset (Finset (Fin n))) :
    ∃ (T : Finset (Fin n))
      (L : Matrix ↥T ↥(univ.image (column G)) (ZMod p)),
      T.card=componentDim p G ∧ Function.Injective L.col ∧ G.card≤(binarySupports L).card := by
  classical
  let M (A : G) := indicator (ZMod p) A.val
  let V := span (ZMod p) (Set.range M)
  let C := univ.image (column G)
  have orig (z : C) : ∃ i, column G i=z.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp z.property
    exact ⟨i,hi⟩
  let repr (z : C) := (orig z).choose
  have re (z : C) : column G (repr z)=z.val := (orig z).choose_spec
  obtain ⟨T,A,size,decode⟩ := pivot_normalization V
  let enc (x : G) := univ.filter (fun i : T => M x i.val=1)
  have binary (x : G) (i : Fin n) : M x i=0 ∨ M x i=1 := by
    by_cases h : i∈x.val <;> simp [M,indicator,h]
  have dec (x : G) : rowSum A (enc x)=M x :=
    decode ⟨M x,subset_span (Set.mem_range_self x)⟩ (binary x)
  let L := A.submatrix id repr
  have restricted (x : G) (z : C) : rowSum L (enc x) z=M x (repr z) := by
    simpa [L,rowSum,Finset.sum_apply] using congrFun (dec x) (repr z)
  refine ⟨T,L,size,?_,?_⟩
  · intro z w h
    apply Subtype.ext
    rw [←re z,←re w]
    ext X
    simp only [column,mem_filter]
    refine and_congr_right fun hX => ?_
    let x : G := ⟨X,hX⟩
    have eq : M x (repr z)=M x (repr w) := by
      rw [←restricted x z,←restricted x w]
      simp only [rowSum,Finset.sum_apply]
      exact sum_congr rfl (fun i _ => congrFun h i)
    by_cases hz : repr z ∈ X <;> by_cases hw : repr w ∈ X <;> simp_all [M,x,indicator]
  · rw [←Fintype.card_coe,←card_univ]
    apply card_le_card_of_injOn enc
    · intro x _
      exact mem_filter.mpr ⟨mem_univ _,fun z => restricted x z ▸ binary x (repr z)⟩
    · intro x _ y _ eq
      have rows := (dec x).symm.trans ((congrArg (rowSum A) eq).trans (dec y))
      apply Subtype.ext
      apply Finset.ext
      intro i
      have h := congrFun rows i
      change (if i∈x.val then (1:ZMod p) else 0)=(if i∈y.val then 1 else 0) at h
      by_cases hx : i∈x.val <;> by_cases hy : i∈y.val <;> simp [hx,hy] at h ⊢

end
end Oddtown
