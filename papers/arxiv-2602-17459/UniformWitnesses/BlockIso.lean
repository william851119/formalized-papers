import UniformWitnesses.ConstructionIso

namespace UniformWitnesses.Construction.Blocks
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {s a : ℕ}

private def tagCenter (M : Blocks V s) (h : M.P.card=a) (i : Fin a) : V :=
  ((M.P.equivFinOfCardEq h).symm i).val

private theorem center_valid (M : Blocks V s) (h : M.P.card=a) (i : Fin a) :
    tagCenter M h i∈M.P := ((M.P.equivFinOfCardEq h).symm i).property

private theorem center_surj (M : Blocks V s) (h : M.P.card=a) {v : V} (hv : v∈M.P) :
    ∃ i, tagCenter M h i=v :=
  ⟨M.P.equivFinOfCardEq h ⟨v,hv⟩,by simp [tagCenter]⟩

private def tagLeaf (M : Blocks V s) (h : M.P.card=a) (i : Fin a) (j : Fin s) : V :=
  (((M.S (tagCenter M h i)).equivFinOfCardEq (M.size _ (center_valid M h i))).symm j).val

private theorem leaf_valid (M : Blocks V s) (h : M.P.card=a) (i : Fin a) (j : Fin s) :
    tagLeaf M h i j∈M.S (tagCenter M h i) := (Subtype.property _)

private theorem leaf_surj (M : Blocks V s) (h : M.P.card=a) (i : Fin a) {v : V}
    (hv : v∈M.S (tagCenter M h i)) : ∃ j, tagLeaf M h i j=v :=
  ⟨(M.S _).equivFinOfCardEq (M.size _ (center_valid M h i)) ⟨v,hv⟩,by simp [tagLeaf]⟩

private def tag (M : Blocks V s) (h : M.P.card=a) : Unit ⊕ (Fin a ⊕ Fin a × Fin s) → V
  | .inl _ => M.z
  | .inr (.inl i) => tagCenter M h i
  | .inr (.inr (i,j)) => tagLeaf M h i j

private theorem tag_inj (M : Blocks V s) (h : M.P.card=a) : Function.Injective (tag M h) := by
  have ci : Function.Injective (tagCenter M h) := Subtype.val_injective.comp (M.P.equivFinOfCardEq h).symm.injective
  have li (i : Fin a) : Function.Injective (tagLeaf M h i) :=
    Subtype.val_injective.comp ((M.S _).equivFinOfCardEq (M.size _ (center_valid M h i))).symm.injective
  have cz (i : Fin a) : M.z≠tagCenter M h i := fun e => M.fresh (e ▸ center_valid M h i)
  have out (i : Fin a) (j : Fin s) : tagLeaf M h i j∉M.K :=
    disjoint_left.mp (M.tail _ (center_valid M h i)) (leaf_valid M h i j)
  have zleaf (i : Fin a) (j : Fin s) : M.z≠tagLeaf M h i j :=
    fun e => out i j (e ▸ mem_insert_self _ _)
  have cleaf (i j : Fin a) (k : Fin s) : tagCenter M h i≠tagLeaf M h j k :=
    fun e => out j k (e ▸ mem_insert_of_mem (center_valid M h i))
  rintro (⟨⟩|i|⟨i,j⟩) (⟨⟩|l|⟨l,m⟩) eq <;> simp only [tag] at eq
  · rfl
  · exact (cz _ eq).elim
  · exact (zleaf _ _ eq).elim
  · exact (cz _ eq.symm).elim
  · rw [ci eq]
  · exact (cleaf _ _ _ eq).elim
  · exact (zleaf _ _ eq.symm).elim
  · exact (cleaf _ _ _ eq.symm).elim
  · have il : i=l := by
      by_contra ne
      exact disjoint_left.mp (M.separate _ (center_valid M h i) _ (center_valid M h l) (fun he => ne (ci he)))
        (leaf_valid M h i j) (eq ▸ leaf_valid M h l m)
    subst l
    rw [li _ eq]

private theorem aligned (M N : Blocks V s) (p : M.P.card=N.P.card) [Fintype V] :
    ∃ e : Equiv.Perm V, e M.z=N.z ∧ M.P.map e.toEmbedding=N.P ∧
      ∀ i∈M.P, (M.S i).map e.toEmbedding=N.S (e i) := by
  obtain ⟨e,eq⟩ := Equiv.Perm.exists_extending_pair (tag M p) (tag N rfl) (tag_inj M p) (tag_inj N rfl)
  have ec (i : Fin _) : e (tagCenter M p i)=tagCenter N rfl i := eq (.inr (.inl i))
  have el (i : Fin _) (j : Fin s) : e (tagLeaf M p i j)=tagLeaf N rfl i j := eq (.inr (.inr (i,j)))
  refine ⟨e,eq (.inl ()),?_,?_⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      obtain ⟨j,rfl⟩ := center_surj M p hi
      simpa only [Equiv.coe_toEmbedding,ec] using center_valid N rfl j
    · intro hv
      obtain ⟨i,rfl⟩ := center_surj N rfl hv
      exact mem_map.mpr ⟨_,center_valid M p i,ec i⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := center_surj M p hi
    rw [ec]
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      obtain ⟨l,rfl⟩ := leaf_surj M p j hx
      simpa only [Equiv.coe_toEmbedding,el] using leaf_valid N rfl j l
    · intro hv
      obtain ⟨l,rfl⟩ := leaf_surj N rfl j hv
      exact mem_map.mpr ⟨_,leaf_valid M p j l,el j l⟩

/-- All choices of the disjoint blocks at the same parameters in §3.2 give
isomorphic families. -/
theorem choices_isomorphic [Fintype V] (M N : Blocks V s) (d : ℕ)
    (p : M.P.card=N.P.card) (half : d<2*s) : Isomorphic (M.F d) (N.F d) := by
  obtain ⟨e,ez,ep,es⟩ := aligned M N p
  have ek : M.K.map e.toEmbedding=N.K := by simp [K,map_insert,ez,ep]
  let E := (Equiv.finsetCongr e).toEmbedding
  have maps {X : Finset V} (hX : X∈M.F d) : X.map e.toEmbedding∈N.F d := by
    have tail : (X.map e.toEmbedding)\N.K=(X\M.K).map e.toEmbedding := by rw [map_sdiff,ek]
    have size : ((X\M.K).map e.toEmbedding).card≤d := by simpa using M.tail_le hX
    have own : N.owner ((X\M.K).map e.toEmbedding)=e (M.owner (X\M.K)) := by
      by_cases sp : ∃ i∈M.P, M.S i⊆X\M.K
      · obtain ⟨i,ip,sub⟩ := sp
        rw [M.owner_eq half (M.tail_le hX) ip sub]
        apply N.owner_eq half size
        · rw [←ep]
          exact mem_map.mpr ⟨_,ip,rfl⟩
        · rw [←es i ip]
          exact map_subset_map.mpr sub
      · rw [M.owner_default (by simpa using sp),ez]
        apply N.owner_default
        intro i ip sub
        rw [←ep] at ip
        obtain ⟨v,vp,rfl⟩ := mem_map.mp ip
        rw [Equiv.coe_toEmbedding,←es v vp] at sub
        exact sp ⟨v,vp,map_subset_map.mp sub⟩
    refine N.mem_F.mpr ⟨by simpa using (M.mem_F.mp hX).1,?_⟩
    rw [tail,own]
    exact mem_map.mpr ⟨_,(M.mem_F.mp hX).2,rfl⟩
  have eq : (M.F d).map E=N.F d := by
    apply eq_of_subset_of_card_le
    · intro X hX
      obtain ⟨Y,hY,rfl⟩ := mem_map.mp hX
      exact maps hY
    · rw [card_map]
      exact le_of_eq ((family_card N.owner N.z (mem_insert_self _ _) N.owner_mem d).trans
        (family_card M.owner M.z (mem_insert_self _ _) M.owner_mem d).symm)
  refine ⟨e,fun X => ?_⟩
  change X∈M.F d ↔ E X∈N.F d
  rw [←eq,mem_map']

end
end UniformWitnesses.Construction.Blocks
