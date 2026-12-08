import EvenDegeneracy.Random.Bits

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def merge (T : Finset I) (u : ↥T → Bit) (v : {i : I // i∉T} → Bit) (i : I) : Bit :=
  if h : i∈T then u ⟨i,h⟩ else v ⟨i,h⟩

omit [Fintype I] in
theorem merge_inside (T : Finset I) (u : ↥T → Bit) (v : {i : I // i∉T} → Bit) (i : ↥T) :
    merge T u v i.val=u i := by simp [merge,i.property]

omit [Fintype I] in
theorem merge_outside (T : Finset I) (u : ↥T → Bit) (v : {i : I // i∉T} → Bit) (i : I) (hi : i∉T) :
    merge T u v i=v ⟨i,hi⟩ := by simp [merge,hi]

theorem iid_split (p : ℝ) (hp : 0≤p) (hq : p≤1) (T : Finset I) (f : (I→Bit)→ℝ) :
    (∑ x,(iidBits p hp hq I).mass x*f x) = ∑ v,(iidBits p hp hq {i : I // i∉T}).mass v *
      ∑ u,(iidBits p hp hq (↥T)).mass u * f (merge T u v) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : I=>i∈T) (fun _=>Bit)
  rw [←e.symm.sum_comp (fun x=>(iidBits p hp hq I).mass x*f x),Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  change (∏i,bitMass p (merge T u v i))*f (merge T u v) = _
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun i=>i∈T) (fun i=>bitMass p (merge T u v i)),
    show Subtype.fintype (fun i=>i∈T)=Finset.Subtype.fintype T from Subsingleton.elim ..]
  have outside (i : {i : I // i∉T}) : merge T u v i.val=v i := merge_outside ..
  simp only [merge_inside,outside,iidBits]
  ring

omit [DecidableEq I] in
theorem prob_indicator (P : Law I) (E : I→Prop) : prob P E=∑i,P.mass i*(if E i then 1 else 0) := by
  apply sum_congr rfl
  intro i _
  by_cases h:E i <;> simp [h]

omit [Fintype I] in
theorem parity_merge (T A : Finset I) (sub : T⊆A) (u : ↥T → Bit) (v : {i : I // i∉T} → Bit) :
    (∑i∈A,merge T u v i) = (∑i,u i) + ∑i∈A,merge T (fun _=>0) v i := by
  have inT : (∑i∈T,merge T u v i)=∑i,u i := by
    rw [←sum_attach T (merge T u v)]
    simp only [merge_inside]
    rfl
  have zero : (∑i∈T,merge T (fun _=>0) v i)=0 := sum_eq_zero (fun i hi=>by simp [merge,hi])
  have off : (∑i∈A\T, merge T u v i)=∑i∈A\T, merge T (fun _=>0) v i :=
    sum_congr rfl (fun i hi=>by simp [merge,(mem_sdiff.mp hi).2])
  rw [←sum_sdiff sub (f:=merge T u v),←sum_sdiff sub (f:=merge T (fun _=>0) v),inT,zero,off,add_zero,add_comm]

end
end EvenDegeneracy.Random
