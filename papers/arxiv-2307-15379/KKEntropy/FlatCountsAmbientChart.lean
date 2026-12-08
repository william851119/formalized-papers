import KKEntropy.FlatCountsFrames
import KKEntropy.FlatCountsChange
import KKEntropy.Joints.Coordinates

namespace KKEntropy.Questions.ThreeFlatConfiguration
open FlatCounts FlatCounts.Jets Kakeya MvPolynomial Module Finset
open scoped Classical
noncomputable section
variable {P L : Type*} [Fintype P] {r : ℕ} (C : ThreeFlatConfiguration P L r)
    (d : L→ℕ) (rank : ∀ l,finrank ℝ (C.flat l).direction=d l) (p : P)
    (dims : (∑ i,d (C.pick p i))=r)

def ambientIndex : Fin r ≃ C.Index d p :=
  (Fintype.equivFinOfCardEq (by simp [Index,dims])).symm

def ambientChart : (Fin r→ℝ) ≃ᵃ[ℝ] (Fin r→ℝ) :=
  ((C.jointBasis d rank p dims).reindex (C.ambientIndex d p dims).symm).equivFun.symm.toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ _ (C.point p))

omit [Fintype P] in
theorem ambientChart_apply (w : C.Index d p → ℝ) :
    C.ambientChart d rank p dims (w ∘ C.ambientIndex d p dims) =
      C.point p + ∑ z, w z • C.jointVector d rank p z := by
  let e := C.ambientIndex d p dims
  change C.point p+((C.jointBasis d rank p dims).reindex e.symm).equivFun.symm (w ∘ e)=_
  rw [Basis.equivFun_symm_apply]
  simp only [Basis.reindex_apply,Equiv.symm_symm,C.jointBasis_apply,Function.comp_apply]
  exact congrArg (C.point p + ·) (e.sum_comp (fun z => w z • C.jointVector d rank p z))

/-- The ambient chart sends a displacement inside a single marked block
to the corresponding displacement on its actual affine flat. -/
theorem ambientChart_site (i : Fin 3) (q : sites C.pick (C.pick p i)) :
    C.ambientChart d rank p dims
      ((onBlock (fun j => d (C.pick p j)) i
        (C.flatCoordinate d rank (C.pick p i) q -
          C.flatCoordinate d rank (C.pick p i) (site C.pick p i))) ∘ C.ambientIndex d p dims)
      = C.point q := by
  let l := C.pick p i
  let y := C.flatCoordinate d rank l q - C.flatCoordinate d rank l (site C.pick p i)
  change C.ambientChart d rank p dims
    ((onBlock (fun j => d (C.pick p j)) i y) ∘ C.ambientIndex d p dims)=_
  rw [C.ambientChart_apply]
  rw [Fintype.sum_sigma]
  rw [sum_eq_single i]
  ·
    simp only [onBlock,Fin.cast_eq_self,jointVector]
    have atQ := C.coordinate_sum d rank l q
    have atP := C.coordinate_sum d rank l (site C.pick p i)
    change _ = C.point p - C.origin l at atP
    change C.point p + (∑ j, (C.flatCoordinate d rank l q j -
      C.flatCoordinate d rank l (site C.pick p i) j) • (C.frame d rank l j).val) = _
    simp only [sub_smul,sum_sub_distrib,atQ,atP]
    abel
  · intro j _ ne
    simp [onBlock,ne]
  · simp

/-- Write the ambient polynomial in the concatenated bases of its three
marked flats, with the origin at the current joint. -/
def inBlocks : Poly (Fin r) ℝ →ₐ[ℝ] Poly (C.Index d p) ℝ :=
  (rename (C.ambientIndex d p dims)).comp (Joints.pull (C.ambientChart d rank p dims)).toAlgHom

omit [Fintype P] in
theorem inBlocks_degree (f : Poly (Fin r) ℝ) :
    (C.inBlocks d rank p dims f).totalDegree ≤ f.totalDegree :=
  (totalDegree_rename_le ..).trans (Joints.degree_pull _ _)

omit [Fintype P] in
theorem inBlocks_vanishes (f : Poly (Fin r) ℝ) (w : C.Index d p → ℝ) (t : ℕ) :
    Vanishes t w (C.inBlocks d rank p dims f) ↔
      Vanishes t (C.ambientChart d rank p dims (w ∘ C.ambientIndex d p dims)) f := by
  let e := C.ambientIndex d p dims
  change Vanishes t w (rename e (Joints.pull _ f)) ↔ _
  calc
    _ ↔ Vanishes t (w ∘ e) (Joints.pull (C.ambientChart d rank p dims) f) := by
      simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using
        vanishes_rename e (w ∘ e) (Joints.pull (C.ambientChart d rank p dims) f) t
    _ ↔ _ := Joints.vanishes_pull ..

omit [Fintype P] in
theorem inBlocks_origin (f : Poly (Fin r) ℝ) (t : ℕ) :
    Vanishes t 0 (C.inBlocks d rank p dims f) ↔ Vanishes t (C.point p) f := by
  rw [C.inBlocks_vanishes,C.ambientChart_apply]
  simp

end
end KKEntropy.Questions.ThreeFlatConfiguration
