import ConvexHoles.DoubleWindowRules
import ConvexHoles.DoubleWedgeExtension

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- Transport a sign certificate on named vertices to the finite set they enumerate. -/
theorem NamedPlane.certified_hole {n : ℕ} (P : NamedPlane n) (onto : Function.Surjective P.label)
    {w : Fin 5 ↪ Fin n} (cert : FiveCycleCertificate (fun a b c =>
      tripleSign (P.label a).val (P.label b).val (P.label c).val) w) :
    Finset.univ.image (fun i=>(P.label (w i)).val) ∈ holes P.ambient 5 := by
  apply certified_five_hole P.ambient P.gp (w.trans P.label)
  refine ⟨cert.1,?_⟩
  intro x out
  obtain ⟨j,rfl⟩ := onto x
  exact cert.2 j (fun i e=>out i (congrArg P.label e))

/-- A pentagon produced by the adjacent-wedge obstruction has both colors
in the convex window after removal of the ninth point. It therefore gives
an actual mixed five-hole in the complete configuration. -/
theorem divided_hole_of_window_refutation {A B : Finset (Space 2)} {W : Set (Space 2)}
    (gp : GeneralPosition (A∪B)) (cv : Convex ℝ W) (P : NamedPlane 9)
    (onto : Function.Surjective P.label)
    (known : ∀x∈A∪B,x∈W → x∈P.ambient) (sub : P.ambient⊆A∪B)
    (inside : ∀i : Fin 9,i.val<8 → (P.label i).val∈W)
    (left : ∀i : Fin 9,i.val<4 → (P.label i).val∈A)
    (right : ∀i : Fin 9,4 ≤ i.val → (P.label i).val∈B)
    (sep : ∀a<4,∀b<9,4≤b → P.point a 0<P.point b 0)
    (turns : ∀t∈doubleTurns,tripleSign (P.point t.1) (P.point t.2.1) (P.point t.2.2)=true)
    (outside : ¬(tripleSign (P.point 0) (P.point 1) (P.point 8)=true ∧
      tripleSign (P.point 0) (P.point 8) (P.point 3)=true))
    (refute : DoubleWindowCounter → False) : (dividedHoles A B).Nonempty := by
  let z := (P.label 8).val
  have ne {i : Fin 9} (small : i.val<8) : (P.label i).val≠z := by
    intro eq
    have eq' := P.label.injective (Subtype.ext eq)
    have bad : i.val=8 := congrArg Fin.val eq'
    omega
  by_contra no
  apply refute
  refine ⟨P,sep,turns,outside,?_⟩
  rintro w ⟨i,hi⟩ ⟨j,low,high⟩ cert
  apply no
  apply window_test_point_hole (z:=z) gp cv known sub _ (P.certified_hole onto cert)
  · constructor
    · refine ⟨(P.label (w i)).val,mem_inter.mpr ⟨mem_erase.mpr ⟨ne (by omega),?_⟩,left _ hi⟩⟩
      exact mem_image_of_mem _ (mem_univ i)
    · refine ⟨(P.label (w j)).val,mem_inter.mpr ⟨mem_erase.mpr ⟨ne high,?_⟩,right _ low⟩⟩
      exact mem_image_of_mem _ (mem_univ j)
  · intro x xd different
    obtain ⟨j,hj⟩ := onto ⟨x,xd⟩
    have eq : (P.label j).val=x := congrArg Subtype.val hj
    rw [←eq]
    apply inside
    by_contra! high
    have same : j=8 := Fin.ext (by have := j.isLt; change j.val=8; omega)
    exact different (eq.symm.trans (congrArg (fun k=>(P.label k).val) same))

end
end ConvexHoles
