import KKEntropy.LinearFamilies
import KKEntropy.Questions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace KKEntropy
open Finset
open scoped Classical
noncomputable section

namespace LinearSystem
/-- For an indexed family of vectors the rank criterion in the finite-field
application to Theorem 1.3 on page 15
coincides with linear independence, including the empty tuple. -/
theorem good_iff_independent {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype K] [Fintype V] {d k : ℕ} (w : Fin k→Nonzero V) :
    (system (K:=K) (V:=V) d).good (bag w) ↔ LinearIndependent K (fun i => (w i).val) := by
  rw [good_bag,linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin]
  have set_eq : {v : V | ∃ x∈bag w,x.val=v}=Set.range (fun i => (w i).val) := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,rfl⟩ := mem_bag.mp hx
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,mem_bag.mpr ⟨i,rfl⟩,rfl⟩
  rw [generated,set_eq,eq_comm]
  rfl
end LinearSystem

namespace Questions
/-- In the literal partition condition of Question 5.1, each of the three
four-edges automatically lies in the six-set: all three complements have
at least two elements, and their cardinalities sum to six. -/
theorem goodSix_partition {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (D : Finset V)
    (six : D.card=6) (four : ∀ E∈H,E.card=4) :
    goodSix H D=true ↔ ∃ A∈H, ∃ B∈H, ∃ C∈H, Disjoint (D\A) (D\B) ∧
      Disjoint (D\A) (D\C) ∧ Disjoint (D\B) (D\C) ∧ (D\A)∪(D\B)∪(D\C)=D := by
  rw [goodSix_iff]
  constructor
  · rintro ⟨A,hA,B,hB,C,hC,_,_,_,ab,ac,bc,all⟩
    exact ⟨A,hA,B,hB,C,hC,ab,ac,bc,all⟩
  · rintro ⟨A,hA,B,hB,C,hC,ab,ac,bc,all⟩
    have count := congrArg card all
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),
      card_union_of_disjoint ab,six] at count
    have lower (E) (hE : E∈H) : 2≤(D\E).card := by
      have h := card_le_card_sdiff_add_card (s:=D) (t:=E)
      rw [six,four E hE] at h
      omega
    have contains (E) (hE : E∈H) (size : (D\E).card=2) : E⊆D := by
      have h := card_sdiff_add_card_inter D E
      rw [size,six] at h
      have eq : D∩E=E := eq_of_subset_of_card_le inter_subset_right (by rw [four E hE]; omega)
      exact eq ▸ inter_subset_left
    have a := lower A hA
    have b := lower B hB
    have c := lower C hC
    exact ⟨A,hA,B,hB,C,hC,contains A hA (by omega),contains B hB (by omega),
      contains C hC (by omega),ab,ac,bc,all⟩
end Questions

end
end KKEntropy
