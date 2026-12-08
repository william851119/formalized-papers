import EvenDegeneracy.UWFrozen

namespace EvenDegeneracy.UW
open Finset
open scoped Classical
noncomputable section

private def sameResidue {s N : ℕ} (hs : 0<s) :
    {i : Fin N // i.val%s=N%s} ≃ Fin (N/s) where
  toFun i := ⟨i.val.val/s,by
    have le : i.val.val/s≤N/s := Nat.div_le_div_right i.val.isLt.le
    apply lt_of_le_of_ne le
    intro eq
    have same : i.val.val=N := by
      calc i.val.val = i.val.val%s+s*(i.val.val/s) := (Nat.mod_add_div ..).symm
           _ = N%s+s*(N/s) := by rw [i.property,eq]
           _ = N := Nat.mod_add_div ..
    exact (ne_of_lt i.val.isLt) same⟩
  invFun j := ⟨⟨N%s+s*j.val,by
    have h := Nat.mul_lt_mul_of_pos_left j.isLt hs
    calc N%s+s*j.val < N%s+s*(N/s) := by omega
         _ = N := Nat.mod_add_div ..⟩,by simp⟩
  left_inv i := Subtype.ext (Fin.ext (by simpa [i.property] using Nat.mod_add_div i.val.val s))
  right_inv j := Fin.ext (by simp [Nat.add_mul_div_left,hs,Nat.div_eq_of_lt (Nat.mod_lt _ hs)])

namespace Prefix
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (F : Prefix V s)

theorem left_card : F.left.card=Fintype.card V-F.targets.length-F.order.length := by
  have disj : Disjoint F.targets.toFinset F.order.toFinset := by
    apply disjoint_left.mpr
    intro v ht ho
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ho)
    exact F.outside _ (List.mem_toFinset.mp ht) (F.cyclic j).1
  rw [left,card_sdiff_of_subset (subset_univ _),removed_eq F.tr F.success,F.all_pivots]
  change _ - (F.targets.toFinset ∪ F.order.toFinset).card = _
  rw [card_union_of_disjoint disj,List.toFinset_card_of_nodup F.nd,List.toFinset_card_of_nodup F.order_nodup,card_univ]
  omega

theorem current_card :
    (F.candidateBlock F.order.length).card=
      (blockAt F.B F.hs F.order.length).card-F.order.length/s := by
  let block := blockAt F.B F.hs F.order.length
  let idx := (univ : Finset (Fin F.order.length)).filter fun j=>j.val%s=F.order.length%s
  have ci : idx.card=F.order.length/s := by
    have e : ↥idx ≃ {i : Fin F.order.length // i.val%s=F.order.length%s} :=
      Equiv.subtypeEquivRight (fun i=>by simp [idx])
    simpa using Fintype.card_congr (e.trans (sameResidue F.hs))
  have cb (j : Fin F.order.length) : F.order.get j∈block ↔ j.val%s=F.order.length%s := by
    change _∈F.B _ ↔ _
    rw [F.partition]
    simp only [(F.cyclic j).1,(F.cyclic j).2,true_and,Nat.add_right_cancel_iff]
  have removed_block : block ∩ F.order.toFinset=idx.image F.order.get := by
    ext v
    constructor
    · intro h
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (mem_inter.mp h).2)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(cb j).mp (mem_inter.mp h).1⟩,rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨(cb j).mpr (mem_filter.mp hj).2,List.mem_toFinset.mpr (List.get_mem ..)⟩
  have eq : F.candidateBlock F.order.length=block \ (block ∩ F.order.toFinset) := by
    rw [F.current_candidates,left,removed_eq F.tr F.success,F.all_pivots]
    ext v
    change v∈block ∩ (_ \ (_ ∪ _)) ↔ _
    have off : v∈block → v∉F.targets.toFinset := fun hv ht=>
      F.outside _ (List.mem_toFinset.mp ht) ((F.partition _ _).mp hv).1
    simp only [mem_inter,mem_sdiff,mem_univ,true_and,mem_union]
    tauto
  rw [eq,card_sdiff_of_subset inter_subset_left,removed_block,
    card_image_of_injective _ (List.nodup_iff_injective_get.mp F.order_nodup),ci]

end Prefix
end
end EvenDegeneracy.UW
