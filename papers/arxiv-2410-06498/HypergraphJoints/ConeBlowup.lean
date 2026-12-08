import HypergraphJoints.ConeCopies

namespace HypergraphJoints.Cone
open Finset Function
open scoped Classical
noncomputable section
variable {d : ℕ} (a : Fin d→ℕ)

abbrev Copies := (j : Fin d) × Fin (a j)

/-- One copy of each vertex of a given edge. The first coordinate retains
the original label even when two vertex classes have different sizes. -/
def transversal (e : Finset (Fin d)) (f : (j : e)→Fin (a j.val)) : Finset (Copies a) :=
  univ.image (fun j : e => (⟨j.val,f j⟩ : Copies a))

def blowEdges (H : Finset (Finset (Fin d))) : Finset (Finset (Copies a)) :=
  H.biUnion fun e => univ.image (transversal a e)

theorem blowEdges_card_le (H : Finset (Finset (Fin d))) :
    (blowEdges a H).card≤∑e∈H,∏j∈e,a j := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro e _
  apply card_image_le.trans
  rw [card_univ,Fintype.card_pi]
  simp only [Fintype.card_fin,←attach_eq_univ,prod_attach,le_refl]

def representatives (f : (j : Fin d)→Fin (a j)) : Fin d ↪ Copies a :=
  ⟨fun j=>⟨j,f j⟩,fun _ _ h=>congrArg Sigma.fst h⟩

private theorem map_representatives (f : (j : Fin d)→Fin (a j)) (e : Finset (Fin d)) :
    e.map (representatives a f)=transversal a e (fun j=>f j.val) := by
  ext v
  simp only [mem_map,transversal,mem_image,mem_univ,true_and,Subtype.exists]
  exact ⟨fun ⟨j,hj,eq⟩=>⟨j,hj,eq⟩,fun ⟨j,hj,eq⟩=>⟨j,hj,eq⟩⟩

private theorem full_inj : Injective (fun f : (j : Fin d)→Fin (a j) => univ.map (representatives a f)) := by
  intro f g eq
  funext j
  change univ.map (representatives a f)=univ.map (representatives a g) at eq
  have mem : (representatives a f j)∈univ.map (representatives a g) := by
    rw [←eq]
    exact mem_map_of_mem _ (mem_univ j)
  obtain ⟨k,_,eq⟩:=mem_map.mp mem
  obtain rfl : k=j := congrArg Sigma.fst eq
  exact (eq_of_heq (Sigma.mk.inj_iff.mp eq).2).symm

theorem blowEdges_supports (H : Finset (Finset (Fin d))) :
    ∏j,a j ≤ (supports H 0 (blowEdges a H)).card := by
  let assignments := univ.image (fun f : (j : Fin d)→Fin (a j) => univ.map (representatives a f))
  have size : assignments.card=∏j,a j := by
    rw [card_image_of_injective _ (full_inj a),card_univ,Fintype.card_pi]
    simp
  rw [←size]
  apply card_le_card
  intro D hD
  obtain ⟨f,_,rfl⟩:=mem_image.mp hD
  let forget := (Equiv.sumEmpty (Fin d) (Fin 0)).toEmbedding
  have forget_faces (e : Finset (Fin d)) : (coneEdge 0 e).map forget=e := by
    ext j
    constructor
    · intro h
      obtain ⟨v,inside,rfl⟩:=mem_map.mp h
      cases v with
      | inl v => change v∈e; simpa [coneEdge] using inside
      | inr v => exact v.elim0
    · intro h
      exact mem_map.mpr ⟨Sum.inl j,by simpa [coneEdge] using h,rfl⟩
  refine mem_supports.mpr ⟨forget.trans (representatives a f),?_,?_⟩
  · rw [←map_map]
    simp [forget]
  · intro e he
    rw [←map_map,forget_faces,map_representatives]
    exact mem_biUnion.mpr ⟨e,he,mem_image_of_mem _ (mem_univ _)⟩

end
end HypergraphJoints.Cone
