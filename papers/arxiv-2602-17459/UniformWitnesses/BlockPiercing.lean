import UniformWitnesses.Blocks

namespace UniformWitnesses.Construction.Blocks
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {s : ℕ} (M : Blocks V s)

private theorem groups_disjoint {i j : V} (hi : i∈M.P) (hj : j∈M.P) (ne : i≠j) :
    Disjoint (insert i (M.S i)) (insert j (M.S j)) := by
  apply disjoint_left.mpr
  intro a hai haj
  rcases mem_insert.mp hai with rfl|hai <;> rcases mem_insert.mp haj with eq|haj
  · exact ne eq
  · exact disjoint_left.mp (M.tail _ hj) haj (mem_insert_of_mem hi)
  · exact disjoint_left.mp (M.tail _ hi) hai (eq ▸ mem_insert_of_mem hj)
  · exact disjoint_left.mp (M.separate _ hi _ hj ne) hai haj

variable [Fintype V]
private theorem single_mem {d : ℕ} {i : V} {A : Finset V} (ik : i∈M.K)
    (out : A⊆univ\M.K) (size : A.card=d) (own : M.owner A=i) : insert i A∈M.F d := by
  have absent : i∉A := fun h => (mem_sdiff.mp (out h)).2 ik
  apply M.mem_F.mpr
  refine ⟨by rw [card_insert_of_notMem absent,size],?_⟩
  have tail : insert i A \ M.K=A := by
    ext v
    constructor
    · intro h
      rcases mem_insert.mp (mem_sdiff.mp h).1 with rfl|ha
      · exact False.elim ((mem_sdiff.mp h).2 ik)
      · exact ha
    · exact fun h => mem_sdiff.mpr ⟨mem_insert_of_mem h,(mem_sdiff.mp (out h)).2⟩
  simp [tail,own]

/-- A smaller transversal must first hit every special center or its block.
Replacing any center it uses by a point of that block leaves room for a
default-class member disjoint from the transversal. -/
theorem piercing {d : ℕ} (positive : 0<s) (sd : s≤d) (half : d<2*s)
    (room : d+M.P.card≤(univ\M.K).card) : Piercing (M.F d) M.K.card := by
  refine ⟨⟨M.K,rfl,fun _ h => centers_hit M.owner_mem h⟩,?_⟩
  intro T hits
  by_contra! small
  let U : Finset V := univ\M.K
  have kc : M.K.card=M.P.card+1 := card_insert_of_notMem M.fresh
  have many (D : Finset V) (dc : D.card≤T.card) : d≤(U\D).card := by
    have h := card_sdiff_add_card_inter U D
    have h' := card_le_card (inter_subset_right (s₁:=U) (s₂:=D))
    change d+M.P.card≤U.card at room
    omega
  have forced (i : V) (ip : i∈M.P) : i∈T ∨ (M.S i∩T).Nonempty := by
    by_contra! bad
    have clear : M.S i⊆U\T := by
      intro v hv
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (M.tail i ip) hv⟩,
        fun ht => (not_nonempty_iff_eq_empty.mpr bad.2) ⟨v,mem_inter.mpr ⟨hv,ht⟩⟩⟩
    obtain ⟨A,sa,au,ac⟩ := exists_subsuperset_card_eq clear (by rwa [M.size _ ip]) (many T le_rfl)
    have hX := M.single_mem (mem_insert_of_mem ip) (au.trans sdiff_subset) ac
      (M.owner_eq half ac.le ip sa)
    obtain ⟨v,hv⟩ := hits _ hX
    have ⟨hvA,hvT⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvA with rfl|ha
    · exact bad.1 hvT
    · exact (mem_sdiff.mp (au ha)).2 hvT
  have group_hit (i : V) (ip : i∈M.P) : ((insert i (M.S i))∩T).Nonempty := by
    rcases forced _ ip with h|⟨v,h⟩
    · exact ⟨i,mem_inter.mpr ⟨mem_insert_self _ _,h⟩⟩
    · exact ⟨v,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp h).1,(mem_inter.mp h).2⟩⟩
  let g (i : V) := if h : i∈M.P then (group_hit i h).choose else M.z
  have gs (i : V) (hi : i∈M.P) : g i∈insert i (M.S i) ∧ g i∈T := by
    simpa [g,hi] using (group_hit i hi).choose_spec
  have znot : M.z∉T := by
    intro zT
    have inj : Set.InjOn g (M.P : Set V) := by
      intro i hi j hj eq
      by_contra ne
      exact disjoint_left.mp (M.groups_disjoint hi hj ne) (gs i hi).1 (eq ▸ (gs j hj).1)
    have into : M.P.image g⊆T.erase M.z := by
      rintro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      refine mem_erase.mpr ⟨?_,(gs i hi).2⟩
      intro eq
      rcases mem_insert.mp (gs i hi).1 with gi|gi
      · exact M.fresh ((gi.symm.trans eq) ▸ hi)
      · exact disjoint_left.mp (M.tail i hi) gi (eq ▸ mem_insert_self _ _)
    have bound := card_le_card into
    rw [card_image_iff.mpr inj,card_erase_of_mem zT] at bound
    have tpos := card_pos.mpr ⟨_,zT⟩
    omega
  have alive (i : V) (ip : i∈M.P) : (M.S i).Nonempty := card_pos.mp (by rwa [M.size _ ip])
  let f (i : V) := if h : i∈M.P then (alive i h).choose else i
  let D := T.image f
  have avoids (i : V) (hi : i∈M.P) : (M.S i∩D).Nonempty := by
    rcases forced _ hi with h|⟨a,ha⟩
    · exact ⟨f i,mem_inter.mpr ⟨by simpa [f,hi] using (alive i hi).choose_spec,mem_image_of_mem _ h⟩⟩
    · have ⟨as,at'⟩ := mem_inter.mp ha
      have ap : a∉M.P := fun h => disjoint_left.mp (M.tail i hi) as (mem_insert_of_mem h)
      exact ⟨a,mem_inter.mpr ⟨as,by simpa [D,f,ap] using mem_image_of_mem f at'⟩⟩
  obtain ⟨A,au,ac⟩ := exists_subset_card_eq (many D card_image_le)
  have none (i : V) (hi : i∈M.P) (sub : M.S i⊆A) : False := by
    obtain ⟨a,ha⟩ := avoids i hi
    exact (mem_sdiff.mp (au (sub (mem_inter.mp ha).1))).2 (mem_inter.mp ha).2
  have hX := M.single_mem (mem_insert_self _ _) (au.trans sdiff_subset) ac (M.owner_default none)
  obtain ⟨v,hv⟩ := hits _ hX
  have ⟨hvA,hvT⟩ := mem_inter.mp hv
  rcases mem_insert.mp hvA with rfl|va
  · exact znot hvT
  · have ⟨vu,vd⟩ := mem_sdiff.mp (au va)
    have vp : v∉M.P := fun h => (mem_sdiff.mp vu).2 (mem_insert_of_mem h)
    exact vd (by simpa [D,f,vp] using mem_image_of_mem f hvT)

end
end UniformWitnesses.Construction.Blocks
