import BrownErdosSos.TriplePeelCount
import BrownErdosSos.PackingCopies
import BrownErdosSos.Densities

namespace BrownErdosSos.Triple
open Finset
open scoped Classical
noncomputable section
variable {V : Type} (H : Graph V)

def inclusion : ↥(vertices H) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
def onSupport : Graph ↥(vertices H) :=
  univ.filter fun e=>e.map (inclusion H)∈H

theorem onSupport_eq : Packing.relabel (inclusion H) (onSupport H)=H := by
  ext e
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hx).2
  · intro he
    let e' := (univ : Finset ↥(vertices H)).filter fun u=>u.val∈e
    have eq : e'.map (inclusion H)=e := by
      ext v
      constructor
      · intro mem
        obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
        exact (mem_filter.mp hx).2
      · intro hv
        let x : ↥(vertices H) := ⟨v,edge_subset_vertices he hv⟩
        exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
    exact mem_map.mpr ⟨e',mem_filter.mpr ⟨mem_univ _,eq ▸ he⟩,eq⟩

theorem onSupport_card : (onSupport H).card=H.card :=
  (Packing.card_relabel (inclusion H) (onSupport H)).symm.trans (congrArg card (onSupport_eq H))

theorem onSupport_free {p k} (f : Free H p k) : Free (onSupport H) p k := by
  intro A sub n
  have inside : Packing.relabel (inclusion H) A⊆H := by
    apply Subset.trans (s₂:=Packing.relabel (inclusion H) (onSupport H)) _ (subset_of_eq (onSupport_eq H))
    exact map_subset_map.mpr sub
  have lower := f _ inside ((Packing.card_relabel ..).trans n)
  simpa [Packing.vertices_relabel] using lower

def allPairSeed (un : Uniform H 3) (nonempty : H.Nonempty) : Seed ↥(vertices H) 3 2 where
  E := onSupport H
  J := univ.powersetCard 2
  nonemptyE := card_pos.mp ((onSupport_card H) ▸ card_pos.mpr nonempty)
  uniformE := by
    intro e he
    have ok := un _ (mem_filter.mp he).2
    simpa using ok
  uniformJ := fun _ he=>(mem_powersetCard.mp he).2
  spanning := by
    have v := congrArg vertices (onSupport_eq H)
    rw [Packing.vertices_relabel] at v
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy,eq⟩ := mem_map.mp ((subset_of_eq v.symm) x.property)
    exact (Subtype.ext eq : y=x) ▸ hy
  reserved := by
    intro p hp
    simp only [shadow,mem_biUnion] at hp
    obtain ⟨_,_,member⟩ := hp
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp member).2⟩

def SeedBound (k : ℕ) (L : ℝ) := ∀(W : Type) [Fintype W] (S : Seed W 3 2),
    StrictFree S.E (3-2) 2 k→GirthAbove S (k/2)→S.ratio/2≤L

theorem strict_density_bound {k : ℕ} {L : ℝ} (bound : SeedBound k L) (nonneg : 0≤L)
    (un : Uniform H 3) (free : StrictFree H (3-2) 2 k) : (H.card:ℝ)≤L*((vertices H).card:ℝ)^2 := by
  rcases H.eq_empty_or_nonempty with rfl|ne
  · simp [vertices]
  let S := allPairSeed H un ne
  have sfree : StrictFree S.E (3-2) 2 k :=
    ⟨onSupport_free H free.1,fun j lo hi=>onSupport_free H (free.2 j lo hi)⟩
  have girth : GirthAbove S (k/2) := fun p pc out=>(out (mem_powersetCard.mpr ⟨subset_univ _,pc⟩)).elim
  have h := bound _ S sfree girth
  have hc : S.E.card=H.card := onSupport_card H
  have jc : S.J.card=(vertices H).card.choose 2 := by simp [S,allPairSeed,card_powersetCard]
  have pos : 0<(S.J.card:ℝ) := by exact_mod_cast positive_pairs S
  unfold Seed.ratio at h
  have edges := (div_le_iff₀ pos).mp ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp h)
  have co : 2*((vertices H).card.choose 2)≤(vertices H).card^2 := by
    rw [Nat.choose_two_right,pow_two,Nat.mul_comm 2]
    exact (Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have est : (2:ℝ)*S.J.card≤((vertices H).card:ℝ)^2 := by rw [jc]; exact_mod_cast co
  rw [hc] at edges
  exact edges.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left est nonneg)

end
end BrownErdosSos.Triple
