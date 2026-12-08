import EdgeInducibility.LocalDensity

namespace EdgeInducibility.LocalGraph
open Finset
open scoped Classical
noncomputable section
variable {U V W : Type*}

def Iso.restrict {G : LocalGraph V} {H : LocalGraph W} (e : Iso G H) (S : Finset V) :
    Iso (G.restrict S) (H.restrict (S.map e.vertex.toEmbedding)) where
  vertex := e.vertex.subtypeEquiv (fun _=>(mem_map' e.vertex.toEmbedding).symm)
  signs v := e.signs v.val
  preserves u v i j := e.preserves u.val v.val i j

theorem copies_le_of_iso [Fintype U] [Fintype V] [Fintype W] (L : LocalGraph U)
    {G : LocalGraph V} {H : LocalGraph W} (e : Iso G H) : copies L G≤copies L H := by
  apply card_le_card_of_injOn e.vertex.finsetCongr _ e.vertex.finsetCongr.injective.injOn
  rintro S hS
  obtain ⟨f⟩ := mem_copySets.mp hS
  exact mem_copySets.mpr ⟨f.trans (e.restrict S)⟩

theorem count_le_extremum_card [Fintype V] [Fintype W] (G : LocalGraph V) (a : Bool) (H : LocalGraph W)
    (allowed : a=true → H.Acyclic) : copies G H≤G.extremum (Fintype.card W) a := by
  let e := Fintype.equivFin W
  let K := H.clone e.symm
  let f : H.Iso K := ⟨e,fun _=>Equiv.refl _,by intro u v i j; simp [K,clone]⟩
  exact (copies_le_of_iso G f).trans (count_le_extremum G a K (fun ha=>acyclic_clone (allowed ha) _))

end
end EdgeInducibility.LocalGraph
