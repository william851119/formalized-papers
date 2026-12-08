import BrownErdosSos.Forest
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {H : Graph V} {d t k : ℕ}

theorem component_shadow_bound (C : Components H t) :
    ∑ F∈C.parts,(shadow F t).card≤(Fintype.card V).choose t := by
  rw [← card_biUnion C.shadow_apart,← card_univ,← card_powersetCard]
  apply card_le_card (biUnion_subset.mpr ?_)
  intro F _ p mark
  obtain ⟨_,_,_,size⟩ := mem_shadow.mp mark
  exact mem_powersetCard.mpr ⟨subset_univ _,size⟩

theorem clean_odd_upper (un : Uniform H (d+t)) (hd : 0<d) (ht : 2≤t) (hk : 0<k)
    (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    (2*(d+t).choose t-1)*H.card ≤ 2*(Fintype.card V).choose t := by
  obtain ⟨C⟩ := exists_components H t
  let A (i : C.parts) := ((C.connected _ i.property).crossings (C.subset i.property) un ht hd hk free clean).some
  let c := (d+t).choose t
  have cp : 0<c := Nat.choose_pos (by omega)
  have total : ∑ i : C.parts,i.val.card=H.card := by simpa [sum_attach] using C.card_sum
  have sh (i : C.parts) : (shadow i.val t).card=i.val.card*(c-1)+1 :=
    (C.connected _ i.property).shadow_count (C.subset i.property) un hk free clean
  have degree (i : C.parts) : (A i).marks.card=i.val.card*c := by
    rw [(A i).marks_count,sh]
    have parts := (A i).count
    have eq : c=(c-1)+1 := by omega
    conv_rhs => rw [eq,Nat.mul_add,Nat.mul_one]
    omega
  have forest := incidence_forest_bound (fun i=>(A i).marks) (component_forest C A un hk free clean)
  simp only [degree,← sum_mul,total,Fintype.card_coe,Fintype.card_finset_len] at forest
  have shadow : ∑ i : C.parts,(shadow i.val t).card≤(Fintype.card V).choose t := by
    rw [sum_coe_sort C.parts (fun F=> (shadow F t).card)]
    exact component_shadow_bound C
  simp only [sh,sum_add_distrib,← sum_mul,total,sum_const,card_univ,Fintype.card_coe,
    Nat.nsmul_eq_mul,Nat.mul_one] at shadow
  have coef : 2*c-1=c+(c-1) := by omega
  change (2*c-1)*H.card≤_
  rw [coef,Nat.add_mul,Nat.mul_comm c H.card,Nat.mul_comm (c-1) H.card]
  change H.card*c≤C.parts.card+(Fintype.card V).choose t at forest
  omega

/-- Theorem 2.4. The bound holds for every k, including the odd k for
which the construction in Section 3 attains the limiting coefficient. -/
theorem theorem2_4 {r t k : ℕ} (ht : 2≤t) (tr : t<r) (hk : 2≤k) (n : ℕ) :
    (2*r.choose t-1)*g r t k n≤2*n.choose t := by
  have den : 0<2*r.choose t-1 := by have := Nat.choose_pos tr.le; omega
  rw [Nat.mul_comm,← Nat.le_div_iff_mul_le den]
  apply maximum_le
  intro H un h
  rw [Nat.le_div_iff_mul_le den,Nat.mul_comm]
  obtain ⟨free,clean⟩ := h
  have rd : r-t+t=r := Nat.sub_add_cancel tr.le
  have raw := clean_odd_upper (H:=H) (d:=r-t) (t:=t) (k:=k) (rd.symm ▸ un)
    (Nat.sub_pos_of_lt tr) ht (by omega) free clean
  simpa only [rd,Fintype.card_fin] using raw

end
end BrownErdosSos
