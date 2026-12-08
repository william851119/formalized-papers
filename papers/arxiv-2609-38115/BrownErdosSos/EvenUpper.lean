import BrownErdosSos.EvenCycle
import BrownErdosSos.OddUpper

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H : Graph V} {d t k : ℕ}

theorem diamond_of_two {D : Graph V} (sub : D⊆H) (un : Uniform H (d+t)) (size : D.card=2)
    (span : (vertices D).card=d*D.card+t) : IsDiamond H t D := by
  rw [size] at span
  obtain ⟨b,a,ne,rfl⟩ := card_eq_two.mp size
  have hb := sub (mem_insert_self ..)
  have ha := sub (mem_insert_of_mem (mem_singleton_self _))
  have count := card_union_add_card_inter b a
  rw [vertices_insert,vertices_singleton] at span
  rw [un _ ha,un _ hb,span] at count
  exact ⟨a,ha,b,hb,ne,by omega,rfl⟩

private theorem crossing_diamonds (C : Components H t) (A : (i : C.parts)→Crossings i.val t)
    (un : Uniform H (d+t)) (hk : 0<k) (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    ∑i,(A i).sets.card≤(diamonds H t).card := by
  let set (i : C.parts) := (A i).sets.image (A i).support
  have card i : (set i).card=(A i).sets.card := card_image_of_injOn (A i).injOn
  have data (i) {D} (h : D∈set i) : D⊆i.val ∧ D.Nonempty ∧ D∈diamonds H t := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    have inside := (A i).inside q hq
    have sub := inside.trans (C.subset i.property)
    have tight := ((A i).connected q hq).tight sub un hk free clean
    exact ⟨inside,((A i).connected q hq).nonempty,(diamond_of_two sub un ((A i).size q hq) tight.2).mem⟩
  have dis : ((univ : Finset C.parts) : Set C.parts).PairwiseDisjoint set := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro D di dj
    obtain ⟨e,de⟩ := (data _ di).2.1
    exact disjoint_left.mp (C.apart i.property j.property (fun eq=>ne (Subtype.ext eq)))
      ((data _ di).1 de) ((data _ dj).1 de)
  have total := card_biUnion dis
  have cap : (univ.biUnion set).card≤(diamonds H t).card :=
    card_le_card (biUnion_subset.mpr fun i _ D h=>(data i h).2.2)
  simpa only [total,card] using cap

theorem missing_count [Fintype V] (H : Graph V) (t : ℕ) :
    Fintype.card (Missing H t)+(shadow H t).card=(Fintype.card V).choose t := by
  let T := (univ : Finset V).powersetCard t
  have sub : shadow H t⊆T := by
    intro p hp; obtain ⟨_,_,_,cc⟩ := mem_shadow.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ _,cc⟩
  let iso : Missing H t ≃ ↥(T\shadow H t) := {
    toFun q := ⟨q.val.val,mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,q.val.property⟩,q.property⟩⟩
    invFun q := ⟨⟨q.val,(mem_powersetCard.mp (mem_sdiff.mp q.property).1).2⟩,(mem_sdiff.mp q.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Fintype.card_congr iso,Fintype.card_coe,card_sdiff_add_card_eq_card sub]
  simp [T]

theorem clean_even_upper [Fintype V] (un : Uniform H (d+t)) (hd : 0<d) (ht : 2≤t) (r4 : 4≤d+t)
    (hk : 0<k) (even : Even k) (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    (d+t).choose t*H.card≤(Fintype.card V).choose t := by
  let labels (D : diamonds H t) := (exists_markedDiamond (mem_filter.mp D.property).2
    un hk ht hd r4 free clean).some
  have forest := incidence_forest_bound (fun D=>(labels D).ends) (claim2_15 labels hk even un free clean)
  simp only [MarkedDiamond.ends_card,sum_const,card_univ,Fintype.card_coe,Nat.nsmul_eq_mul] at forest
  have missing : (diamonds H t).card≤Fintype.card (Missing H t) := by omega
  obtain ⟨C⟩ := exists_components H t
  let A (i : C.parts) := ((C.connected _ i.property).crossings (C.subset i.property) un ht hd hk free clean).some
  have charged := (crossing_diamonds C A un hk free clean).trans missing
  have total : ∑i : C.parts,i.val.card=H.card := by simpa [sum_attach] using C.card_sum
  have count : C.parts.biUnion (fun F=>shadow F t)=shadow H t := by
    ext p; constructor
    · intro hp
      obtain ⟨F,hf,fp⟩ := mem_biUnion.mp hp
      obtain ⟨e,he,pe,pc⟩ := mem_shadow.mp fp
      exact mem_shadow.mpr ⟨e,C.subset hf he,pe,pc⟩
    · intro hp; obtain ⟨e,he,pe,pc⟩ := mem_shadow.mp hp
      rw [← C.cover] at he
      obtain ⟨F,hf,ef⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨F,hf,mem_shadow.mpr ⟨e,ef,pe,pc⟩⟩
  have sumSh : ∑i : C.parts,(shadow i.val t).card=(shadow H t).card := by
    rw [sum_coe_sort C.parts (fun F=>(shadow F t).card),← card_biUnion C.shadow_apart,count]
  let c := (d+t).choose t
  have cp : 0<c := Nat.choose_pos (by omega)
  have each (i : C.parts) : (shadow i.val t).card+(A i).sets.card=i.val.card*c := by
    rw [(C.connected _ i.property).shadow_count (C.subset i.property) un hk free clean]
    have parts := (A i).count
    have eq : c=(c-1)+1 := by omega
    conv_rhs => rw [eq,Nat.mul_add,Nat.mul_one]
    change i.val.card*(c-1)+1+_=_; omega
  have summed := sum_congr (s₁:=univ) rfl (fun i _=>each i)
  simp only [sum_add_distrib,← sum_mul,total,sumSh] at summed
  have all := missing_count H t
  change c*H.card≤_; rw [Nat.mul_comm]; omega

end
end BrownErdosSos.EvenUpper

namespace BrownErdosSos

/-- Theorem 2.6. For even k in the nonexceptional uniformities, the
clean family has at most the partial Steiner packing number of edges. -/
theorem theorem2_6 {r t k : ℕ} (ht : 2≤t) (tr : t<r) (r4 : 4≤r) (hk : 2≤k) (even : Even k) (n : ℕ) :
    r.choose t*g r t k n≤n.choose t := by
  have den := Nat.choose_pos tr.le
  rw [Nat.mul_comm,← Nat.le_div_iff_mul_le den]
  apply maximum_le
  intro H un h
  rw [Nat.le_div_iff_mul_le den,Nat.mul_comm]
  have rd := Nat.sub_add_cancel tr.le
  have bound := EvenUpper.clean_even_upper (H:=H) (d:=r-t) (t:=t) (rd.symm ▸ un)
    (Nat.sub_pos_of_lt tr) ht (rd.symm ▸ r4) (show 0<k by omega) even h.1 h.2
  simpa only [rd,Fintype.card_fin] using bound

end BrownErdosSos
