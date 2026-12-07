import ConvexHoles.HarborthRules
import ConvexHoles.CriticalReduction

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

theorem ten_point_hole_of_certificate (finite : UncoloredFive 10) (V : Finset (Space 2))
    (gp : GeneralPosition V) (size : V.card=10) : (holes V 5).Nonempty := by
  obtain ⟨r,inj⟩ := shear_exists V
  have xn : xCoord r ≠ 0 := by
    intro eq
    have h := congrArg (fun f : Space 2 →ₗ[ℝ] ℝ => f (EuclideanSpace.single (0 : Fin 2) 1)) eq
    simpa [xCoord,EuclideanSpace.proj,EuclideanSpace.single_apply] using h
  obtain ⟨E,coord⟩ := chart_of_functional (xCoord r) xn
  obtain ⟨e,mono⟩ := sorted_labeling V (xCoord r) inj size
  let A := V.image E
  let q : Fin 10 ↪ ↥A := {
    toFun i := ⟨E (e i).val,mem_image_of_mem E (e i).property⟩
    inj' := fun _ _ eq => e.injective (Subtype.ext (E.injective (congrArg Subtype.val eq))) }
  let σ i j k := tripleSign (q i).val (q j).val (q k).val
  have sorted : StrictMono fun i => (q i).val 0 := by
    intro i j before
    change E (e i).val 0 < E (e j).val 0
    simpa only [coord] using mono before
  have pack : SortedPacketConstraints σ := fun i j k l ij jk kl => signature_packet (sorted ij) (sorted jk) (sorted kl)
  have eq : extendSigns σ = σ := by
    funext i j k
    exact extendSigns_sound A (generalPosition_linear_image E V gp) q i j k
  obtain ⟨w,certificate⟩ := finite σ pack
  rw [eq] at certificate
  exact ⟨_,labeled_five_hole V gp E e w certificate⟩


theorem both_five_of_harborth (finite : UncoloredFive 10) : BothFiveDivided := by
  intro A B gp split ca cb na nb
  obtain ⟨L,sep⟩ := split
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x ha hb => (sep x ha x hb).false)
  obtain ⟨H,hit⟩ := ten_point_hole_of_certificate finite (A∪B) gp (by rw [card_union_of_disjoint dis,ca,cb])
  obtain ⟨hc,sub,cv,_⟩ := mem_holes.mp hit
  have mixed {A B : Finset (Space 2)} (incl : H ⊆ A∪B) (card : B.card=5) (nonconvex : ¬ConvexPosition B) :
      (H∩A).Nonempty := by
    by_contra none
    have hb : H ⊆ B := by
      intro x hx
      exact (mem_union.mp (incl hx)).resolve_left (fun ha => none ⟨x,mem_inter.mpr ⟨hx,ha⟩⟩)
    have eq := eq_of_subset_of_card_le hb (by omega)
    exact nonconvex (eq ▸ cv)
  exact ⟨H,mem_filter.mpr ⟨hit,mixed sub cb nb,mixed (by simpa [union_comm] using sub) ca na⟩⟩

end
end ConvexHoles
