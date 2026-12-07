import UniformWitnesses.Construction

namespace UniformWitnesses.Construction
open Finset
open scoped Classical
noncomputable section

/-- The nondistinguished centers have one disjoint s-block each, and z is the last center. -/
structure Blocks (V : Type*) [DecidableEq V] (s : ℕ) where
  z : V
  P : Finset V
  fresh : z∉P
  S : V → Finset V
  size : ∀ i∈P, (S i).card=s
  tail : ∀ i∈P, Disjoint (S i) (insert z P)
  separate : ∀ i∈P, ∀ j∈P, i≠j → Disjoint (S i) (S j)

namespace Blocks
variable {V : Type*} [DecidableEq V] {s : ℕ} (M : Blocks V s)
def K := insert M.z M.P
def owner (A : Finset V) :=
  if h : ∃ i∈M.P, M.S i⊆A then h.choose else M.z

theorem owner_mem (A : Finset V) : M.owner A∈M.K := by
  unfold owner
  split
  next h => exact mem_insert_of_mem h.choose_spec.1
  next => exact mem_insert_self _ _

theorem owner_eq {A : Finset V} {d : ℕ} (half : d<2*s) (ac : A.card≤d)
    {i : V} (hi : i∈M.P) (sub : M.S i⊆A) : M.owner A=i := by
  have ex : ∃ j∈M.P, M.S j⊆A := ⟨i,hi,sub⟩
  rw [owner,dif_pos ex]
  by_contra neq
  have bound := card_le_card (union_subset ex.choose_spec.2 sub)
  rw [card_union_of_disjoint (M.separate _ ex.choose_spec.1 i hi neq),M.size _ ex.choose_spec.1,
    M.size i hi] at bound
  omega

theorem owner_default {A : Finset V} (none : ∀ i∈M.P, ¬M.S i⊆A) : M.owner A=M.z := by
  rw [owner,dif_neg]
  simpa using none

theorem owner_special {A : Finset V} (h : M.owner A≠M.z) :
    M.owner A∈M.P ∧ M.S (M.owner A)⊆A := by
  by_cases ex : ∃ i∈M.P, M.S i⊆A
  · simpa only [owner,dif_pos ex] using ex.choose_spec
  · exact False.elim (h (by simp [owner,ex]))

variable [Fintype V]
def F (d : ℕ) := family M.K M.owner d

theorem mem_F {d : ℕ} {X : Finset V} :
    X∈M.F d ↔ X.card=d+1 ∧ M.owner (X\M.K)∈X := mem_family

theorem tail_le {d : ℕ} {X : Finset V} (hX : X∈M.F d) : (X\M.K).card≤d := by
  have h := centers_hit M.owner_mem hX
  have pos := card_pos.mpr h
  have hcard := (M.mem_F.mp hX).1
  have eq := card_sdiff_add_card_inter X M.K
  omega

/-- Tail witnesses in the case where a distinguished block is contained in the member. -/
theorem special_witness {d : ℕ} (half : d<2*s) {X : Finset V} (hX : X∈M.F d)
    {i : V} (hi : i∈M.P) (sub : M.S i⊆X\M.K) : Missing (M.F d) X (M.S i) := by
  have own := M.owner_eq half (M.tail_le hX) hi sub
  have ix := (M.mem_F.mp hX).2
  rw [own] at ix
  refine ⟨sub.trans sdiff_subset,fun Y hY eq => ?_⟩
  have sy : M.S i⊆Y\M.K := fun a ha =>
    mem_sdiff.mpr ⟨(mem_inter.mp (eq ▸ ha : a∈X∩Y)).2,(mem_sdiff.mp (sub ha)).2⟩
  have iy := (M.mem_F.mp hY).2
  rw [M.owner_eq half (M.tail_le hY) hi sy] at iy
  have ii : i∈M.S i := eq ▸ (mem_inter.mpr ⟨ix,iy⟩ : i∈X∩Y)
  exact (mem_sdiff.mp (sub ii)).2 (mem_insert_of_mem hi)

/-- When the tail contains no block, reserve one element from each block
outside the member's center set that meets its tail. -/
theorem default_witness {d : ℕ} (half : d<2*s) (width : s+M.K.card≤d+1)
    {X : Finset V} (hX : X∈M.F d) (none : ∀ i∈M.P, ¬M.S i⊆X\M.K) :
    ∃ B, Missing (M.F d) X B ∧ B.card=s := by
  let A := X\M.K
  let J := (M.P\X).filter fun i => (A∩M.S i).Nonempty
  let pick (i : V) := if h : (A∩M.S i).Nonempty then h.choose else M.z
  let D := J.image pick
  have chosen {i : V} (hi : i∈J) : pick i∈A∩M.S i := by
    have h := (mem_filter.mp hi).2
    simpa [pick,h] using h.choose_spec
  have jk : J⊆M.K\X := fun i hi => by
    have h := mem_sdiff.mp (mem_filter.mp hi).1
    exact mem_sdiff.mpr ⟨mem_insert_of_mem h.1,h.2⟩
  have dA : D⊆A := by
    rintro _ hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_inter.mp (chosen hj)).1
  have room : s≤(A\D).card := by
    rw [card_sdiff_of_subset dA]
    have dc : D.card≤(M.K\X).card := card_image_le.trans (card_le_card jk)
    have ak := card_sdiff_add_card_inter X M.K
    have ki := card_sdiff_add_card_inter M.K X
    rw [inter_comm M.K X] at ki
    have hcard := (M.mem_F.mp hX).1
    dsimp [A]
    omega
  obtain ⟨B,ba,bc⟩ := exists_subset_card_eq room
  have bx := (ba.trans sdiff_subset).trans (sdiff_subset (s:=X) (t:=M.K))
  refine ⟨B,⟨bx,fun Y hY eq => ?_⟩,bc⟩
  have dis {i : V} (ik : i∈M.K) (ix : i∈X) (iy : i∈Y) : False := by
    have ib : i∈B := eq ▸ (mem_inter.mpr ⟨ix,iy⟩ : i∈X∩Y)
    exact (mem_sdiff.mp (mem_sdiff.mp (ba ib)).1).2 ik
  have zx : M.z∈X := by simpa only [M.owner_default none] using (M.mem_F.mp hX).2
  let i := M.owner (Y\M.K)
  have iy : i∈Y := (M.mem_F.mp hY).2
  have iz : i≠M.z := fun e => dis (mem_insert_self _ _) zx (e ▸ iy)
  have ⟨ip,sy⟩ := M.owner_special iz
  have ix : i∉X := fun h => dis (mem_insert_of_mem ip) h iy
  by_cases hit : (A∩M.S i).Nonempty
  · have ij : i∈J := mem_filter.mpr ⟨mem_sdiff.mpr ⟨ip,ix⟩,hit⟩
    have pp := mem_inter.mp (chosen ij)
    have pb : pick i∈B := eq ▸ (mem_inter.mpr
      ⟨(mem_sdiff.mp pp.1).1,(mem_sdiff.mp (sy pp.2)).1⟩ : pick i∈X∩Y)
    exact (mem_sdiff.mp (ba pb)).2 (mem_image_of_mem _ ij)
  · have sub : B⊆(Y\M.K)\M.S i := by
      intro a ha
      have aa := (mem_sdiff.mp (ba ha)).1
      have ay := (mem_inter.mp (eq ▸ ha : a∈X∩Y)).2
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ay,(mem_sdiff.mp aa).2⟩,
        fun h => hit ⟨a,mem_inter.mpr ⟨aa,h⟩⟩⟩
    have count := card_le_card sub
    rw [card_sdiff_of_subset sy,M.size i ip,bc] at count
    have := M.tail_le hY
    omega

theorem witnesses {d : ℕ} (half : d<2*s) (width : s+M.K.card≤d+1) :
    UniformWitness (M.F d) s := by
  intro X hX
  by_cases ex : ∃ i∈M.P, M.S i⊆X\M.K
  · obtain ⟨i,hi,sub⟩ := ex
    exact ⟨M.S i,M.special_witness half hX hi sub,M.size i hi⟩
  · exact M.default_witness half width hX (by simpa using ex)

end Blocks
end
end UniformWitnesses.Construction
