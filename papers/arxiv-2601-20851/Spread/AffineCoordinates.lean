import Spread.Sections
import Kakeya.AffineMultiplicity
import Kakeya.Lines
import Mathlib.Algebra.MvPolynomial.Funext

/-! Affine polynomial pullback over arbitrary fields, and coordinates adapted to a
transverse section of a line family. -/

namespace Spread
open Kakeya MvPolynomial
open scoped Classical
noncomputable section

section Affine
variable {F σ : Type*} [Field F] [Fintype σ]

private def coordinate (A : (σ → F) →ᵃ[F] (σ → F)) (j : σ) : Poly σ F :=
  C (A 0 j) + ∑ i, C (A.linear (Pi.single i 1) j) * X i

private theorem linear_sum (A : (σ → F) →ᵃ[F] (σ → F)) (p : σ → F) (j : σ) :
    (∑ i, A.linear (Pi.single i 1) j * p i) = A.linear p j := by
  have vec : (∑ i, p i • (Pi.single i (1:F) : σ → F))=p := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
  have h := congrArg (fun v ↦ A.linear v j) vec
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using h

private theorem affine_sum (A : (σ → F) →ᵃ[F] (σ → F)) (p : σ → F) (j : σ) :
    A 0 j + ∑ i, A.linear (Pi.single i 1) j * p i = A p j := by
  rw [linear_sum,add_comm]
  exact (by simpa using (congrFun (A.map_vadd (0 : σ → F) p) j).symm)

def affineSubstitution (A : (σ → F) →ᵃ[F] (σ → F)) : Poly σ F →ₐ[F] Poly σ F :=
  aeval (coordinate A)

theorem eval_affineSubstitution (A : (σ → F) →ᵃ[F] (σ → F)) (x : σ → F) :
    (eval x).comp (affineSubstitution A).toRingHom = eval (A x) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [affineSubstitution]
  · intro j
    simpa [affineSubstitution,coordinate] using affine_sum A x j

private theorem affineSubstitution_inverse (A : (σ → F) ≃ᵃ[F] (σ → F)) :
    (affineSubstitution A.toAffineMap).comp (affineSubstitution A.symm.toAffineMap) = AlgHom.id F (Poly σ F) := by
  ext1 j
  cases finite_or_infinite F with
  | inl h =>
    letI := Fintype.ofFinite F
    exact (Kakeya.affinePullback A).apply_symm_apply (X j)
  | inr h =>
    apply MvPolynomial.funext
    intro p
    have one := RingHom.congr_fun (eval_affineSubstitution A.toAffineMap p) (affineSubstitution A.symm.toAffineMap (X j))
    have two := RingHom.congr_fun (eval_affineSubstitution A.symm.toAffineMap (A p)) (X j)
    exact (one.trans two).trans (by simp)

def affinePullback (A : (σ → F) ≃ᵃ[F] (σ → F)) : Poly σ F ≃ₐ[F] Poly σ F :=
  AlgEquiv.ofAlgHom (affineSubstitution A.toAffineMap) (affineSubstitution A.symm.toAffineMap)
    (affineSubstitution_inverse A) (affineSubstitution_inverse A.symm)

theorem affine_point_order (A : (σ → F) ≃ᵃ[F] (σ → F)) (p : σ → F) (m : ℕ) (f : Poly σ F) :
    Vanishes m p (affinePullback A f) ↔ Vanishes m (A p) f :=
  vanishes_change_coordinates (affinePullback A) p (A p) (eval_affineSubstitution A.toAffineMap p) m f

theorem lineRestriction_affine (A : (σ → F) →ᵃ[F] (σ → F)) (p v : σ → F) :
    (lineRestriction p v).comp (affineSubstitution A).toRingHom = lineRestriction (A p) (A.linear v) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [affineSubstitution,lineRestriction]
  · intro j
    change lineRestriction p v (affineSubstitution A (X j)) = _
    rw [show affineSubstitution A (X j)=coordinate A j by simp [affineSubstitution]]
    simp only [coordinate,map_add,map_sum,map_mul,lineRestriction,eval₂Hom_C,eval₂Hom_X']
    rw [←affine_sum A p j,←linear_sum A v j]
    simp only [map_add,map_sum,map_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    ring_nf
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem affine_line_order (A : (σ → F) ≃ᵃ[F] (σ → F)) (p v : σ → F) (t : F) (m : ℕ) (f : Poly σ F) :
    (Polynomial.X-Polynomial.C t)^m ∣ lineRestriction p v (affinePullback A f) ↔
      (Polynomial.X-Polynomial.C t)^m ∣ lineRestriction (A p) (A.linear v) f := by
  exact congrArg ((Polynomial.X-Polynomial.C t)^m ∣ ·)
    (RingHom.congr_fun (lineRestriction_affine A.toAffineMap p v) f) |>.to_iff

end Affine
section Chart
variable {F : Type*} [Field F] {r : ℕ}

private def Plane.normalLinear (H : Plane F r) : (Fin (r+1) → F) →ₗ[F] (Fin (r+1) → F) where
  toFun x := Fin.cons (pairing H.normal x) (H.chart x)
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pairing,mul_add,Finset.sum_add_distrib]
    · rfl
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,pairing,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    · rfl

private def Plane.flattenMap (H : Plane F r) : (Fin (r+1) → F) →ᵃ[F] (Fin (r+1) → F) where
  toFun x := Fin.cons (pairing H.normal x-H.offset) (H.chart x)
  linear := H.normalLinear
  map_vadd' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change pairing H.normal (y+x)-H.offset=pairing H.normal y+(pairing H.normal x-H.offset)
      simp only [pairing,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      abel
    · rfl

private def Plane.unflatten (H : Plane F r) (z : Fin (r+1) → F) : Fin (r+1) → F :=
  H.axis.insertNth ((z 0+H.offset-∑ j,H.normal (H.axis.succAbove j)*z j.succ)/H.normal H.axis)
    (fun j => z j.succ)

private theorem Plane.flatten_unflatten (H : Plane F r) (z : Fin (r+1) → F) :
    H.flattenMap (H.unflatten z) = z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change pairing H.normal (H.unflatten z)-H.offset=z 0
    rw [pairing,Fin.sum_univ_succAbove _ H.axis]
    simp only [Plane.unflatten,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    field_simp [H.pivot]
    ring
  · change H.unflatten z (H.axis.succAbove j)=z j.succ
    simp [Plane.unflatten]

private theorem Plane.unflatten_flatten (H : Plane F r) (x : Fin (r+1) → F) :
    H.unflatten (H.flattenMap x)=x := by
  change H.axis.insertNth ((pairing H.normal x-H.offset+H.offset-
    ∑ j,H.normal (H.axis.succAbove j)*x (H.axis.succAbove j))/H.normal H.axis) (H.chart x)=x
  rw [sub_add_cancel,pairing, Fin.sum_univ_succAbove _ H.axis, add_sub_cancel_right]
  rw [mul_div_cancel_left₀ _ H.pivot]
  exact Fin.insertNth_self_removeNth _ _

/-- The affine chart has distinguished coordinate n·x−h and keeps the parameterization
of the hyperplane used in the definition of a spread section. -/
def Plane.flatten (H : Plane F r) : (Fin (r+1) → F) ≃ᵃ[F] (Fin (r+1) → F) :=
  AffineEquiv.ofBijective (φ:=H.flattenMap)
    ⟨Function.LeftInverse.injective H.unflatten_flatten,Function.RightInverse.surjective H.flatten_unflatten⟩

theorem Plane.flatten_apply (H : Plane F r) (x : Fin (r+1) → F) :
    H.flatten x=Fin.cons (pairing H.normal x-H.offset) (H.chart x) := rfl

theorem Plane.flatten_plane_iff (H : Plane F r) (x : Fin (r+1) → F) :
    H.flatten x 0=0 ↔ x∈H.carrier := by
  change pairing H.normal x-H.offset=0 ↔ pairing H.normal x=H.offset
  exact sub_eq_zero

def Plane.normalizedSlope (H : Plane F r) (l : Line F (r+1)) (j : Fin r) : F :=
  H.chart l.direction j / pairing H.normal l.direction

def Plane.newParameter (H : Plane F r) (l : Line F (r+1)) (t : F) : F :=
  (t-H.hitParameter l)*pairing H.normal l.direction

theorem Plane.newParameter_bijective (H : Plane F r) (l : Line F (r+1)) (ht : H.transverse l) :
    Function.Bijective (H.newParameter l) := by
  constructor
  · intro x y h
    exact sub_left_injective ((mul_left_inj' ht).mp h)
  · intro u
    refine ⟨u / pairing H.normal l.direction + H.hitParameter l,?_⟩
    simp [Plane.newParameter,show pairing H.normal l.direction ≠ 0 from ht]

theorem Plane.flatten_line (H : Plane F r) (l : Line F (r+1)) (ht : H.transverse l) (t : F) :
    H.flatten (l.atParam t) =
      linePoint (Fin.cons 0 (H.sectionPoint l)) (Fin.cons 1 (H.normalizedSlope l)) (H.newParameter l t) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Plane.flatten_apply,linePoint,Fin.cons_zero,zero_add,mul_one,Plane.newParameter,
      Plane.hitParameter]
    have eq : pairing H.normal (l.atParam t) = pairing H.normal l.origin + t*pairing H.normal l.direction := by
      simp only [pairing,Line.atParam,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      exact congrArg (_+·) (Finset.sum_congr rfl (fun _ _ => by ring))
    rw [eq]
    field_simp [show pairing H.normal l.direction ≠ 0 from ht]
    ring
  · simp only [Plane.flatten_apply,linePoint,Fin.cons_succ,Plane.sectionPoint,Plane.newParameter,
      Plane.normalizedSlope,Plane.chart,Line.atParam]
    field_simp [show pairing H.normal l.direction ≠ 0 from ht]
    ring

end Chart
section Degree
variable {F σ : Type*} [Field F] [Fintype σ]

private theorem degree_coordinate (A : (σ → F) →ᵃ[F] (σ → F)) (j : σ) : (coordinate A j).totalDegree≤1 := by
  apply (totalDegree_add ..).trans (max_le (by simp) ?_)
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul ..).trans (by simp)

theorem affineSubstitution_degree_le (A : (σ → F) →ᵃ[F] (σ → F)) (f : Poly σ F) :
    (affineSubstitution A f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),map_mul,map_prod]
  apply (totalDegree_mul ..).trans
  simp only [affineSubstitution,aeval_C,algebraMap_eq,totalDegree_C,Nat.zero_add]
  apply (totalDegree_finset_prod ..).trans
  apply le_trans (b:=∑ i,m i)
  · apply Finset.sum_le_sum
    intro i _
    simp only [map_pow,aeval_X]
    apply (totalDegree_pow ..).trans
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m i) (degree_coordinate A i)
  · simpa only [← Finsupp.sum_fintype m (fun _ s ↦ s) (fun _ ↦ rfl)] using le_totalDegree hm

theorem affinePullback_degree (A : (σ → F) ≃ᵃ[F] (σ → F)) (f : Poly σ F) :
    (affinePullback A f).totalDegree=f.totalDegree := by
  apply le_antisymm (affineSubstitution_degree_le A.toAffineMap f)
  have h := affineSubstitution_degree_le A.symm.toAffineMap (affinePullback A f)
  change ((affinePullback A).symm (affinePullback A f)).totalDegree ≤ _ at h
  simpa using h

end Degree



end
end Spread
