import ConvexHoles.SignatureWedges

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Sorted labels and their affine coordinate change for a genuine divided
configuration. The fields record the chosen coordinates and color blocks. -/
structure DividedLabels (A B : Finset (Space 2)) where
  chart : Space 2 ≃ₗ[ℝ] Space 2
  labels : Fin (A.card+B.card) ≃ ↥(A∪B)
  sorted : StrictMono (fun i => chart (labels i).val 0)
  left : ∀i,(labels i).val∈A ↔ i.val<A.card
  right : ∀i,(labels i).val∈B ↔ A.card ≤ i.val

def chooseDividedLabels (A B : Finset (Space 2)) (ha : A.Nonempty) (hb : B.Nonempty)
    (L : Space 2 →ₗ[ℝ] ℝ) (sep : ∀a∈A,∀b∈B,L a<L b) : DividedLabels A B :=
  let h := sorted_divided_realization A B ha hb L sep
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2.1,h.choose_spec.choose_spec.2.2⟩

namespace DividedLabels
variable {A B : Finset (Space 2)} (R : DividedLabels A B)
local notation "I" => Fin (A.card+B.card)

def point (i : I) : Space 2 := R.chart (R.labels i).val
def sign (i j k : I) := tripleSign (R.point i) (R.point j) (R.point k)

theorem packet : SortedPacketConstraints R.sign := fun _ _ _ _ ij jk kl =>
  signature_packet (R.sorted ij) (R.sorted jk) (R.sorted kl)

theorem point_injective : Function.Injective R.point := fun _ _ eq =>
  R.labels.injective (Subtype.ext (R.chart.injective eq))

private def imageEmbedding : I ↪ ↥((A∪B : Finset _).image R.chart) := {
  toFun i := ⟨R.point i,mem_image_of_mem _ (R.labels i).property⟩
  inj' := fun _ _ h => R.point_injective (congrArg Subtype.val h) }

theorem extend (gp : GeneralPosition (A∪B)) : extendSigns R.sign=R.sign := by
  funext i j k
  exact extendSigns_sound _ (generalPosition_linear_image _ _ gp) R.imageEmbedding i j k

theorem cycle (gp : GeneralPosition (A∪B)) {w : Fin 5 ↪ I}
    (cross : CrossesColorCut (l:=A.card) (r:=B.card) w) (good : FiveCycleCertificate R.sign w) :
    (dividedHoles A B).Nonempty := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := cross
  exact labeled_divided_cycle _ _ gp R.chart R.labels w good ⟨i,(R.left _).mpr hi⟩ ⟨j,(R.right _).mpr hj⟩

private theorem sign_distinct {i j k : I} (h : R.sign i j k=true) : i≠j ∧ i≠k ∧ j≠k := by
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [sign,tripleSign,planarOrientation,mul_comm] at h

theorem convex_no_left_triangle (cv : ConvexPosition A) : ¬LeftTriangleWitness (l:=A.card) (r:=B.card) R.sign := by
  rintro ⟨p,a,b,c,pL,aL,bL,cL,h⟩
  obtain ⟨ori,s₁,s₂,s₃⟩ := h
  have pointLeft (i : I) (low : i.val<A.card) : R.point i ∈ A.image R.chart :=
    mem_image_of_mem _ ((R.left i).mpr low)
  have ap := (R.sign_distinct s₁).2.1
  have bp := (R.sign_distinct s₂).2.1
  have cp := (R.sign_distinct s₃).2.1
  have convex := (convexPosition_linear_image_iff R.chart A).mpr cv
  apply not_convex_of_triangle (pointLeft p pL)
    (mem_erase.mpr ⟨R.point_injective.ne ap,pointLeft a aL⟩)
    (mem_erase.mpr ⟨R.point_injective.ne bp,pointLeft b bL⟩)
    (mem_erase.mpr ⟨R.point_injective.ne cp,pointLeft c cL⟩) _ _ _ _ convex
  all_goals simp only [sign,tripleSign,decide_eq_true_eq] at *
  exacts [ori,s₁.le,s₂.le,s₃.le]

/-- Reorder a pair of boundary rays to orient the convex sector positively.
Membership of every other original point is then exactly the table test. -/
theorem sector (gp : GeneralPosition (A∪B)) (c u v : I) (cu : c≠u) (cv : c≠v) (uv : u≠v) :
    ∃ i j : I, ((i=u ∧ j=v) ∨ (i=v ∧ j=u)) ∧ R.sign c i j=true ∧
    ∀ p : I,p≠c → p≠u → p≠v →
      ((R.labels p).val∈planarWedge (R.labels c).val (R.labels u).val (R.labels v).val ↔ InSector R.sign c i j p) := by
  have good := generalPosition_linear_image R.chart _ gp
  let V := (A∪B : Finset _).image R.chart
  have mem (i : I) : R.point i∈V := mem_image_of_mem _ (R.labels i).property
  have nz := orientation_nonzero good (mem c) (mem u) (mem v) (R.point_injective.ne cu)
    (R.point_injective.ne cv) (R.point_injective.ne uv)
  have test (a b : I) (ca : c≠a) (cb : c≠b) (pos : R.sign c a b=true)
      (p : I) (pc : p≠c) (pa : p≠a) (pb : p≠b) :
      (R.labels p).val∈planarWedge (R.labels c).val (R.labels a).val (R.labels b).val ↔ InSector R.sign c a b p := by
    rw [←wedge_linear_image_iff R.chart]
    exact mem_wedge_iff_signs good (mem c) (mem a) (mem b) (mem p) (R.point_injective.ne ca)
      (R.point_injective.ne cb) (R.point_injective.ne pc.symm) (R.point_injective.ne pa.symm)
      (R.point_injective.ne pb.symm) pos
  rcases lt_or_gt_of_ne nz with neg|pos
  · have flip : R.sign c v u=true := by
      change decide (0<planarOrientation (R.point c) (R.point v) (R.point u))=true
      rw [orientation_swap]
      simpa using neg
    refine ⟨v,u,Or.inr ⟨rfl,rfl⟩,flip,?_⟩
    intro p pc pu pv
    rw [wedge_swap]
    exact test v u cv cu flip p pc pv pu
  · exact ⟨u,v,Or.inl ⟨rfl,rfl⟩,decide_eq_true pos,test u v cu cv (decide_eq_true pos)⟩

end DividedLabels
end
end ConvexHoles
