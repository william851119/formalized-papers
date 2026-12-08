import KKEntropy.QuestionFlats
import KKEntropy.FlatCountsSites
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace KKEntropy.Questions.ThreeFlatConfiguration
open Finset Module
open scoped Classical
noncomputable section
variable {P L : Type*} [Fintype P] {r : ℕ} (C : ThreeFlatConfiguration P L r)
variable (d : L → ℕ) (rank : ∀ l,finrank ℝ (C.flat l).direction=d l)

def frame (l : L) : Basis (Fin (d l)) ℝ (C.flat l).direction :=
  Module.finBasisOfFinrankEq ℝ _ (rank l)

private theorem site_mem (l : L) (q : FlatCounts.sites C.pick l) : C.point q∈C.flat l := by
  obtain ⟨i,e⟩ := (mem_filter.mp q.property).2
  simpa only [e] using C.incident q i

/-- Choose one origin per marked flat, independent of the joint where the
polynomial will be inspected. -/
def origin (l : L) : Fin r → ℝ :=
  if h : (FlatCounts.sites C.pick l).Nonempty then C.point h.choose else 0

private theorem origin_mem (l : L) (q : FlatCounts.sites C.pick l) : C.origin l∈C.flat l := by
  have h : (FlatCounts.sites C.pick l).Nonempty := ⟨q,q.property⟩
  rw [origin,dif_pos h]
  exact C.site_mem l ⟨h.choose,h.choose_spec⟩

def flatCoordinate (l : L) (q : FlatCounts.sites C.pick l) : Fin (d l) → ℝ :=
  (C.frame d rank l).equivFun ⟨C.point q-C.origin l,
    AffineSubspace.vsub_mem_direction (C.site_mem l q) (C.origin_mem l q)⟩

theorem flatCoordinate_inj (l : L) : Function.Injective (C.flatCoordinate d rank l) := by
  intro p q eq
  have h := (C.frame d rank l).equivFun.injective eq
  have eq' : C.point p-C.origin l=C.point q-C.origin l := congrArg Subtype.val h
  exact Subtype.ext (C.distinct (sub_left_inj.mp eq'))

theorem coordinate_sum (l : L) (q : FlatCounts.sites C.pick l) :
    ∑ j, C.flatCoordinate d rank l q j • ((C.frame d rank l j).val) = C.point q - C.origin l := by
  let v : (C.flat l).direction :=
    ⟨C.point q-C.origin l,AffineSubspace.vsub_mem_direction (C.site_mem l q) (C.origin_mem l q)⟩
  have eq := congrArg (C.flat l).direction.subtype ((C.frame d rank l).sum_repr v)
  simpa only [flatCoordinate,Basis.equivFun_apply,map_sum,map_smul,Submodule.subtype_apply,v] using eq

abbrev Index (p : P) := (i : Fin 3) × Fin (d (C.pick p i))

def jointVector (p : P) (z : C.Index d p) : Fin r → ℝ := (C.frame d rank (C.pick p z.1) z.2).val

omit [Fintype P] in
theorem joint_spans (p : P) : ⊤ ≤ Submodule.span ℝ (Set.range (C.jointVector d rank p)) := by
  let S := Submodule.span ℝ (Set.range (C.jointVector d rank p))
  have part (i : Fin 3) : (C.flat (C.pick p i)).direction ≤ S := by
    intro v hv
    let l := C.pick p i
    let cell : (C.flat l).direction := ⟨v,hv⟩
    have eq := congrArg (C.flat l).direction.subtype ((C.frame d rank l).sum_repr cell)
    simp only [map_sum,map_smul] at eq
    change (C.flat l).direction.subtype cell∈S
    rw [←eq]
    exact S.sum_mem fun j _ => S.smul_mem _ (Submodule.subset_span ⟨⟨i,j⟩,rfl⟩)
  obtain ⟨b,hb⟩ := C.transverse p
  rw [←b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := hb j
  exact part i hi

def jointBasis (p : P) (dims : (∑ i,d (C.pick p i))=r) : Basis (C.Index d p) ℝ (Fin r → ℝ) :=
  basisOfTopLeSpanOfCardEqFinrank _ (C.joint_spans d rank p) (by simp [Index,dims])

omit [Fintype P] in
theorem jointBasis_apply (p : P) (dims : (∑ i,d (C.pick p i))=r) (j : C.Index d p) :
    C.jointBasis d rank p dims j = C.jointVector d rank p j := by
  simp [jointBasis]

include rank in
omit [Fintype P] in
theorem pick_injective (p : P) (dims : (∑ i,d (C.pick p i))=r)
    (positive : ∀ i,0<d (C.pick p i)) : Function.Injective (C.pick p) := by
  intro i j same
  let u : C.Index d p := ⟨i,⟨0,positive i⟩⟩
  let v : C.Index d p := ⟨j,⟨0,positive j⟩⟩
  have vectors : C.jointBasis d rank p dims u = C.jointBasis d rank p dims v := by
    rw [C.jointBasis_apply,C.jointBasis_apply]
    have transport (l l' : L) (e : l=l') (h : 0<d l) (h' : 0<d l') :
        (C.frame d rank l ⟨0,h⟩).val=(C.frame d rank l' ⟨0,h'⟩).val := by subst l'; rfl
    exact transport _ _ same _ _
  exact congrArg Sigma.fst ((C.jointBasis d rank p dims).injective vectors)

end
end KKEntropy.Questions.ThreeFlatConfiguration
