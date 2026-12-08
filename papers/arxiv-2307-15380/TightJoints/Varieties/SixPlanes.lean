import TightJoints.PackingConstruction
import TightJoints.VarietyMultiplicity
import TightJoints.SetTheory.CoordinateFlat
import Mathlib.Data.Fin.VecNotation

namespace TightJoints.Varieties.SixPlanes
open Curves SetTheory SetTheory.Coordinate Finset Module Multiplicity
open scoped Classical
noncomputable section
variable {V K : Type*} [Fintype V] [Field K]
abbrev Faces (V : Type*) [Fintype V] := TightJoints.Extremizer.Faces V 4

private def perm : Fin 5→Fin 6→Fin 6 :=
  ![![5,0,1,4,2,3], ![5,1,2,0,3,4], ![5,2,3,1,4,0], ![5,3,4,2,0,1], ![5,4,0,3,1,2]]

private def pairIndex : Fin 3→Fin 2→Fin 6 := ![![0,1],![2,3],![4,5]]
private def axisOf (t : Fin 5) (z : Fin 3 × Fin 2) := perm t (pairIndex z.1 z.2)
private def missing (t : Fin 5) (a : Fin 3) : Finset (Fin 6) :=
  {axisOf t (a,0),axisOf t (a,1)}

private theorem cycles : (∀t,Function.Bijective (axisOf t)) ∧
    (∀z z' : Fin 5 × Fin 3,missing z.1 z.2=missing z'.1 z'.2 → z=z') ∧
    (∀t a,(missing t a).card=2) := by decide +kernel

private def label (u : Fin 6 ↪ V) (t : Fin 5) (a : Fin 3) : Faces V :=
  ⟨(missing t a)ᶜ.map u,mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_map,card_compl,cycles.2.2,Fintype.card_fin]⟩⟩

private theorem label_inj (u : Fin 6 ↪ V) {s t : Fin 5} {a b : Fin 3}
    (eq : label u s a=label u t b) : (s,a)=(t,b) :=
  cycles.2.1 _ _ (compl_injective (map_injective u (congrArg Subtype.val eq)))

private def triple (u : Fin 6 ↪ V) (t : Fin 5) := univ.image (label u t)

private def tripleEquiv (u : Fin 6 ↪ V) (t : Fin 5) : Fin 3 ≃ ↥(triple u t) :=
  Equiv.ofBijective (fun a=>⟨label u t a,mem_image_of_mem _ (mem_univ a)⟩)
    ⟨fun _ _ eq => congrArg Prod.snd (label_inj u (congrArg Subtype.val eq)),
     fun l => by obtain ⟨a,_,eq⟩ := mem_image.mp l.prop; exact ⟨a,Subtype.ext eq⟩⟩

private theorem label_subset (u : Fin 6 ↪ V) (t : Fin 5) (a : Fin 3) :
    (label u t a).val⊆univ.map u := map_subset_map.mpr (subset_univ _)

private theorem label_omits (u : Fin 6 ↪ V) (t : Fin 5) (a : Fin 3) (j : Fin 2) :
    u (axisOf t (a,j))∉(label u t a).val := by
  change u _∉(missing t a)ᶜ.map u
  rw [mem_map',mem_compl,not_not]
  fin_cases j <;> simp [missing]

private theorem triple_disjoint (u : Fin 6 ↪ V) {s t : Fin 5} (ne : s≠t) : Disjoint (triple u s) (triple u t) := by
  apply disjoint_left.mpr
  rintro _ h h'
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  obtain ⟨b,_,eq⟩ := mem_image.mp h'
  exact ne (congrArg Prod.fst (label_inj u eq)).symm

variable (u : Fin 6 ↪ V) (p : Point 6 K) (W : Faces V→Variety K 6)
    (dim : ∀l,(W l).dim=2) (b : Basis (Fin 6) K (Point 6 K))
    (incident : ∀l,(W l).On p ↔ l.val⊆univ.map u)
    (smooth : ∀l,(h : (W l).On p)→(W l).SmoothAt p h)
    (axes : ∀l,l.val⊆univ.map u → ∀j,u j∉l.val → b j∈(W l).tangent p)

private def indexing (t : Fin 5) : ((l : triple u t) × Fin (W l.val).dim) ≃ Fin 6 :=
  ((Equiv.sigmaCongr (tripleEquiv u t).symm (fun l=>finCongr (dim l.val))).trans
    (Equiv.sigmaEquivProd _ _)).trans (Equiv.ofBijective _ (cycles.1 t))

include dim b incident smooth axes in
private theorem triple_joint (t : Fin 5) : IsJoint W p (triple u t) := by
  let e := indexing u W dim t
  refine ⟨b.reindex e.symm,?_⟩
  intro l
  obtain ⟨a,rfl⟩ := (tripleEquiv u t).surjective l
  let h := (incident _).mpr (label_subset u t a)
  refine ⟨h,smooth _ h,?_⟩
  intro j
  rw [Basis.reindex_apply]
  let j' := Fin.cast (dim (label u t a)) j
  have same : e ⟨tripleEquiv u t a,j⟩=axisOf t (a,j') := by
    change axisOf t ((tripleEquiv u t).symm ((tripleEquiv u t) a),j')=_
    rw [Equiv.symm_apply_apply]
  rw [Equiv.symm_symm,same]
  exact axes _ (label_subset u t a) _ (label_omits u t a j')

private theorem isPacking {A : Type*} (G : Finset (Finset A)) (M : Finset G) :
    M∈packings G ↔ (M : Set G).Pairwise (fun x y=>Disjoint x.val y.val) := by simp [packings]

include u dim b incident smooth axes in
/-- The local calculation in Example 6.2. Four of the six incident
hyperplanes determine each two-flat. Their omitted pairs are the edges
of K₆, and five disjoint perfect matchings realize the packing. -/
theorem packing_five :
    packingNumber (edgesAt W (fun _=> (0 : Fin 1)) (fun _=>3) p)=5 := by
  classical
  let G := edgesAt W (fun _=> (0 : Fin 1)) (fun _=>3) p
  let f (t : Fin 5) : G := ⟨triple u t,(mem_edgesAt ..).mpr ⟨triple_joint u p W dim b incident smooth axes t,fun i=>by
    have same : (triple u t).card=3 := by simpa using (Fintype.card_congr (tripleEquiv u t)).symm
    fin_cases i; simpa using same⟩⟩
  have inj : Function.Injective f := by
    intro t s eq
    by_contra ne
    have ht : label u t 0∈triple u t := mem_image_of_mem _ (mem_univ 0)
    have es : triple u t=triple u s := congrArg Subtype.val eq
    exact (disjoint_left.mp (triple_disjoint u ne) ht) (es ▸ ht)
  have lo : 5≤packingNumber G := by
    let A := univ.image f
    have pm : A∈packings G := by
      apply (isPacking ..).mpr
      intro e he e' he' ne
      obtain ⟨t,_,rfl⟩ := mem_image.mp he
      obtain ⟨s,_,rfl⟩ := mem_image.mp he'
      exact triple_disjoint u (fun eq=>ne (congrArg f eq))
    have sz : A.card=5 := by simp [A,card_image_of_injective _ inj]
    exact sz ▸ le_sup (f:=card) pm
  refine le_antisymm (Finset.sup_le ?_) lo
  intro A pm
  let U := A.biUnion (fun e=>e.val)
  have sz (e : G) : e.val.card=3 := by simpa using ((mem_edgesAt ..).mp e.prop).2 0
  have cnt : U.card=A.card*3 := by
    rw [show U=A.biUnion Subtype.val from rfl,card_biUnion ((isPacking ..).mp pm)]
    simp [sz]
  have sub : U.image Subtype.val⊆(univ.map u).powersetCard 4 := by
    intro E h
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    obtain ⟨e,_,hle⟩ := mem_biUnion.mp hl
    have cond := ((mem_edgesAt ..).mp e.prop).1.choose_spec ⟨l,hle⟩
    exact mem_powersetCard.mpr ⟨(incident _).mp cond.choose,(mem_powersetCard.mp l.prop).2⟩
  have bound := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective,card_powersetCard,card_map,card_univ,Fintype.card_fin,cnt] at bound
  norm_num [Nat.choose] at bound
  omega

end
end TightJoints.Varieties.SixPlanes
