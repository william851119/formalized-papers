import SmallVC.MubayiZhao

namespace SmallVC.MubayiZhao
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {d : ℕ}

omit [Fintype α] in
theorem sum_inter (I K : Finset Bool) (X Y : Finset α) :
    I.disjSum X ∩ K.disjSum Y=(I∩K).disjSum (X∩Y) := by
  ext a
  cases a <;> simp

omit [Fintype α] in
theorem sum_eraseL (I : Finset Bool) (X : Finset α) (b : Bool) :
    (I.disjSum X).erase (.inl b)=(I.erase b).disjSum X := by
  ext a
  cases a <;> simp

omit [Fintype α] in
theorem sum_eraseR (I : Finset Bool) (X : Finset α) (x : α) :
    (I.disjSum X).erase (.inr x)=I.disjSum (X.erase x) := by
  ext a
  cases a <;> simp

private theorem side_extends (P : Data α d) (b : Bool) {Z : Finset α} (small : Z.card=d-1)
    (hd : 1≤d) (hn : d≤Fintype.card α) : ∃ Y∈P.side b, Z ⊆ Y := by
  have fresh : ∃ x, x∉Z ∧ P.mark b∈insert x Z := by
    by_cases inside : P.mark b ∈ Z
    · obtain ⟨x,_,out⟩ := exists_mem_notMem_of_card_lt_card
        (show Z.card < (univ : Finset α).card by rw [card_univ,small]; omega)
      exact ⟨x,out,mem_insert_of_mem inside⟩
    · exact ⟨_,inside,mem_insert_self ..⟩
  obtain ⟨x,xz,m⟩ := fresh
  exact ⟨insert x Z,P.owns b _ (by rw [card_insert_of_notMem xz,small,Nat.sub_add_cancel hd]) m,
    subset_insert ..⟩

private theorem double_traces (P : Data α d) (hd : 1≤d) (hn : d≤Fintype.card α)
    {Z : Finset α} (sz : Z.card=d-1) (z) (hz : z∈(univ : Finset Bool).disjSum Z) :
    ∃ X∈family P, univ.disjSum Z ∩ X = (univ.disjSum Z).erase z := by
  cases z with
  | inl b =>
    obtain ⟨Y,hY,sub⟩ := side_extends P (!b) sz hd hn
    refine ⟨({!b}:Finset Bool).disjSum Y,single_mem P _ hY,?_⟩
    rw [sum_inter,sum_eraseL,univ_inter,inter_eq_left.mpr sub]
    have e : (univ : Finset Bool).erase b = {!b} := by cases b <;> decide
    rw [e]
  | inr x =>
    obtain ⟨t,_,out⟩ := exists_mem_notMem_of_card_lt_card
      (show Z.card < (univ : Finset α).card by rw [card_univ,sz]; omega)
    have xz := inr_mem_disjSum.mp hz
    have size : (insert t (Z.erase x)).card=d-1 := by
      rw [card_insert_of_notMem (fun h => out (mem_of_mem_erase h)),card_erase_of_mem xz]
      have pos := card_pos.mpr ⟨x,xz⟩
      omega
    refine ⟨univ.disjSum (insert t (Z.erase x)),double_mem P size,?_⟩
    rw [sum_inter,sum_eraseR,inter_self,inter_insert_of_notMem out,inter_eq_right.mpr (erase_subset _ _)]

private theorem shared_traces (P : Data α d) (b : Bool) {Z : Finset α}
    (hZ : Z∈P.side b) (hOther : Z∈P.side (!b))
    (z) (hz : z∈({b}:Finset Bool).disjSum Z) :
    ∃ X∈family P, ({b}:Finset Bool).disjSum Z ∩ X = (({b}:Finset Bool).disjSum Z).erase z := by
  cases z with
  | inl j =>
    have jv : j=b := mem_singleton.mp (inl_mem_disjSum.mp hz)
    subst j
    refine ⟨({!b}:Finset Bool).disjSum Z,single_mem P _ hOther,?_⟩
    rw [sum_inter,sum_eraseL,inter_self,erase_singleton]
    congr 1
    exact disjoint_iff_inter_eq_empty.mp (by simp)
  | inr x =>
    have size : (Z.erase x).card=d-1 := by rw [card_erase_of_mem (inr_mem_disjSum.mp hz),side_size P b hZ]
    refine ⟨univ.disjSum (Z.erase x),double_mem P size,?_⟩
    rw [sum_inter,sum_eraseR,inter_univ,inter_eq_right.mpr (erase_subset _ _)]

private theorem maximal_short {β : Type*} [DecidableEq β] {F : Finset (Finset β)}
    {A W : Finset β} (af : A∈F) (size : A.card=d+1) (miss : Missing F A W) (small : W.card=d-1)
    (trace : ∀ z∈A, ∃ X∈F, A∩X = A.erase z) : LargestMissing F A W := by
  refine ⟨miss,?_⟩
  intro C h
  by_contra! big
  have strict := h.card_lt af
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (A\C).card=1 by rw [card_sdiff_of_subset h.1]; omega)
  have inA := (mem_sdiff.mp (show x∈A\C from hx ▸ mem_singleton_self x)).1
  have except : A.erase x=C := by
    apply eq_of_subset_of_card_le _ (by rw [card_erase_of_mem inA]; omega)
    intro z hz
    by_contra absent
    have eq : z=x := mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨mem_of_mem_erase hz,absent⟩)
    exact (mem_erase.mp hz).1 eq
  obtain ⟨X,xf,realized⟩ := trace x inA
  exact h.2 X xf (realized.trans except)

theorem largest (P : Data α d) (hd : 1≤d) (hn : d≤Fintype.card α) :
    ∀ S∈family P, LargestMissing (family P) S (witness P S) := by
  intro S hS
  have m := missing P S hS
  have size := uniform P hd S hS
  rcases family_cases hS with ⟨Z,sz,rfl⟩|⟨b,Z,hZ,rfl⟩
  · exact maximal_short hS size m (by rw [witness_double,card_disjSum,card_empty,zero_add,sz])
      (double_traces P hd hn sz)
  · by_cases other : Z∈P.side (!b)
    · apply maximal_short hS size m _ (shared_traces P b hZ other)
      rw [witness_single,if_pos other,card_disjSum,card_empty,zero_add,
        card_erase_of_mem (shared_marks P b hZ other).2,side_size P b hZ]
    · refine ⟨m,fun C hC => ?_⟩
      have lt := hC.card_lt hS
      rw [witness_single,if_neg other,card_disjSum,card_empty,zero_add,side_size P b hZ]
      omega

end
end SmallVC.MubayiZhao
