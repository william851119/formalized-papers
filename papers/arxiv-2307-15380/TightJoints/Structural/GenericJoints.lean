import TightJoints.Structural.GenericFrame

namespace TightJoints.Structural.Generic
open Finset Function Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {d M : ℕ}

/-- All geometric joints of the specified lines, including potential joints
outside any marked set. The directions at a joint form a basis. -/
def IsJoint (lines : Finset (Set (Space K d))) (p : Space K d) : Prop :=
  ∃ b : Basis (Fin d) K (Space K d), ∀i,Family.line p (b i)∈lines

namespace Family
variable (H : Family K d M)

def points := univ.image H.vertex
def lines := (univ.powersetCard (d-1)).image H.flat

theorem basis_lines_distinct (p : Space K d) (b : Basis (Fin d) K (Space K d)) :
    Injective (fun i=>line p (b i)) := by
  intro i j eq
  by_contra ne
  change line p (b i)=line p (b j) at eq
  have mem : p+(1:K) • b i∈line p (b j) := by rw [←eq]; exact ⟨1,rfl⟩
  obtain ⟨s,eq⟩:=mem
  have vl : s • b j=b i := by simpa only [one_smul] using add_left_cancel eq
  have h := congrArg (fun v=>(b.repr v) i) vl
  simp [b.repr_self,ne] at h

theorem pair_intersection {E F : Layer M (d-1)} (ne : E≠F) :
    ∃D : Layer M d, ∀p, p∈H.flat E.val → p∈H.flat F.val → p=H.vertex D := by
  have rankE := (mem_powersetCard.mp E.property).2
  have rankF := (mem_powersetCard.mp F.property).2
  have apart : ¬ F.val⊆E.val := fun sub=>ne (Subtype.ext (eq_of_subset_of_card_le sub (by omega)).symm)
  have proper : E.val ⊂ E.val∪F.val :=
    ssubset_of_subset_of_ne (subset_union_left ..) (by
      intro eq; exact apart (eq ▸ subset_union_right))
  obtain ⟨D,sub,sz⟩:=exists_subset_card_eq (s:=E.val∪F.val) (show d≤(E.val∪F.val).card by
    have lt:=card_lt_card proper; omega)
  let Z : Layer M d := ⟨D,mem_powersetCard.mpr ⟨subset_univ _,sz⟩⟩
  exact ⟨Z,fun p hE hF=>(H.intersection Z p).mp (fun i hi=> (mem_union.mp (sub hi)).elim (hE i) (hF i))⟩

private theorem extend (hd : 0<d) (large : d≤M) (E : Layer M (d-1)) :
    ∃(D : Layer M d) (i : Fin d), D.val.erase (label D i).val=E.val := by
  have size := (mem_powersetCard.mp E.property).2
  obtain ⟨v,_,fresh⟩:=exists_mem_notMem_of_card_lt_card (s:=E.val) (t:=univ)
    (by rw [card_univ,Fintype.card_fin,size]; omega)
  let D : Layer M d := ⟨insert v E.val,mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_insert_of_notMem fresh,size]; omega⟩⟩
  obtain ⟨i,eq⟩:=(label D).surjective ⟨v,mem_insert_self ..⟩
  exact ⟨D,i,by rw [eq]; exact erase_insert fresh⟩

theorem line_parametrization (hd : 0<d) (large : d≤M) (E : Layer M (d-1)) :
    ∃(D : Layer M d) (i : Fin d), H.flat E.val=line (H.vertex D) (H.axes D i) := by
  obtain ⟨D,i,erase⟩:=extend hd large E
  exact ⟨D,i,erase ▸ H.facet_line D i⟩

theorem lines_distinct (hd : 0<d) (large : d≤M) :
    Set.InjOn H.flat (univ.powersetCard (d-1) : Finset (Finset (Fin M))) := by
  intro E hE F hF eq
  by_contra diff
  let e : Layer M (d-1) := ⟨E,hE⟩
  let f : Layer M (d-1) := ⟨F,hF⟩
  obtain ⟨D,only⟩:=H.pair_intersection (E:=e) (F:=f) (fun h=>diff (congrArg Subtype.val h))
  obtain ⟨Z,i,erase⟩:=extend hd large e
  have describe := H.facet_line Z i
  rw [erase] at describe
  have same (t : K) : H.vertex Z+t • H.axes Z i=H.vertex D := by
    have mem : H.vertex Z+t • H.axes Z i∈H.flat E := describe ▸ ⟨t,rfl⟩
    exact only _ mem (eq ▸ mem)
  have one := (same 1).trans (same 0).symm
  have zero : H.axes Z i=0 := by simpa using add_left_cancel one
  exact (H.axes Z).ne_zero i zero

theorem vertex_joint (D : Layer M d) : IsJoint H.lines (H.vertex D) := by
  refine ⟨H.axes D,fun i=>?_⟩
  rw [←H.facet_line]
  exact mem_image_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_erase_of_mem (label D i).property,(mem_powersetCard.mp D.property).2]⟩)

theorem joint_iff (hd : 2≤d) (p : Space K d) : IsJoint H.lines p ↔ p∈H.points := by
  constructor
  · rintro ⟨b,inc⟩
    let i : Fin d := ⟨0,by omega⟩
    let j : Fin d := ⟨1,by omega⟩
    obtain ⟨E,hE,idE⟩:=mem_image.mp (inc i)
    obtain ⟨F,hF,idF⟩:=mem_image.mp (inc j)
    have diff : E≠F := by
      rintro rfl
      have id := basis_lines_distinct p b (idE.symm.trans idF)
      have impossible := congrArg Fin.val id
      change 0=1 at impossible
      contradiction
    obtain ⟨D,only⟩:=H.pair_intersection (E:=⟨E,hE⟩) (F:=⟨F,hF⟩) (fun h=>diff (congrArg Subtype.val h))
    have through (v : Space K d) : p∈line p v := ⟨0,by simp⟩
    have atD := only p (idE ▸ through _) (idF ▸ through _)
    exact mem_image.mpr ⟨D,mem_univ _,atD.symm⟩
  · intro h
    obtain ⟨D,_,rfl⟩:=mem_image.mp h
    exact H.vertex_joint D

/-- Example 1.1. The d-wise intersections are all joints of the distinct
(d−1)-wise intersection lines. Both cardinalities are exact. -/
theorem example1_1 (hd : 2≤d) (large : d≤M) :
    (∀ p, IsJoint H.lines p ↔ p∈H.points) ∧
    H.points.card=M.choose d ∧ H.lines.card=M.choose (d-1) := by
  refine ⟨H.joint_iff hd,?_,?_⟩
  · rw [points,card_image_of_injective _ H.distinct,card_univ,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  · rw [lines,card_image_of_injOn (H.lines_distinct (by omega) large),card_powersetCard,card_univ,Fintype.card_fin]

/-- In dimension one the sole intersection line is the whole space. -/
theorem one_dimensional (H : Family K 1 M) (p : Space K 1) : IsJoint H.lines p := by
  refine ⟨Pi.basisFun K (Fin 1),?_⟩
  intro i
  apply mem_image.mpr
  refine ⟨∅,by simp,?_⟩
  ext x
  change (∀j∈(∅ : Finset (Fin M)),H.normal j x=H.level j) ↔ ∃t:K,p+t • Pi.basisFun K (Fin 1) i=x
  constructor
  · intro _
    refine ⟨x i-p i,funext fun j=>?_⟩
    obtain rfl : j=i := Subsingleton.elim _ _
    simp [Pi.basisFun_apply]
  · simp

end Family
end
end TightJoints.Structural.Generic
