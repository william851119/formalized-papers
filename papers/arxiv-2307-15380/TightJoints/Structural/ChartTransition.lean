import TightJoints.Structural.AffinePull
import TightJoints.Structural.TransverseRoots

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] {d : ℕ} {C : Configuration K P L d}

theorem affine_at (A : AffineChart K d) (x : Fin d→K) : A x=A.linear x+A 0 := by
  simpa using A.toAffineMap.map_vadd (0 : Fin d→K) x

theorem axis_image (p : P) (i : Fin d) :
    (C.chart p).linear (axis i)=C.direction (C.pick p i) := by
  have e := C.chart_axis p i 1
  have axis_eq : linePoint (0 : Fin d→K) (axis i) 1=(axis i : Fin d→K) := by
    funext j; simp [linePoint]
  rw [axis_eq,affine_at,C.chart_zero,one_smul,add_comm] at e
  exact add_left_cancel e

/-- The actual linear change of coordinates based at p, with the second
chart's original base point q displaced along the shared j-axis. -/
theorem joint_transition (p q : P) (i j : Fin d) (common : C.pick p i=C.pick q j) :
    ∃ (A : (Fin d→K) ≃ₗ[K] (Fin d→K)) (t : K),A (axis i)=axis j ∧
      (∀f : Poly (Fin d) K,pull A.toAffineEquiv (shift (t • axis j) (pull (C.chart q) f))=pull (C.chart p) f) ∧
      ∀ k,k≠j → ∀x,eval ((C.chart p).symm x) (pull A.toAffineEquiv (X k))=(C.chart q).symm x k := by
  let B := (C.chart p).trans (C.chart q).symm
  let A := B.linear
  have same : A (axis i)=axis j := by
    change (C.chart q).linear.symm ((C.chart p).linear (axis i))=axis j
    rw [axis_image,common,←axis_image q j,LinearEquiv.symm_apply_apply]
  obtain ⟨t₁,hp⟩ := C.incident p i
  obtain ⟨t₂,hq⟩ := C.incident q j
  rw [common] at hp
  let t := t₁-t₂
  have origin : B 0=t • axis j := by
    change (C.chart q).symm (C.chart p 0)=_
    rw [C.chart_zero]
    apply (C.chart q).injective
    rw [AffineEquiv.apply_symm_apply]
    have arg : t • (axis j : Fin d→K)=linePoint 0 (axis j) t := by
      ext l; simp [linePoint,Pi.smul_apply]
    rw [arg,C.chart_axis,hp,hq]
    dsimp only [t]; rw [sub_smul]; abel
  have split : A.toAffineEquiv.trans (AffineEquiv.constVAdd K _ (t • axis j))=B := by
    ext x k
    change (t • (axis j : Fin d→K)+A x : Fin d→K) k=B x k
    rw [affine_at B,origin,add_comm]
  refine ⟨A,t,same,fun f => ?_,fun k kj x => ?_⟩
  · rw [←pull_translation,pull_trans,split,pull_trans]
    have eq : B.trans (C.chart q)=C.chart p := by ext x k; simp [B]
    rw [eq]
  · rw [eval_pull,eval_X]
    let y := (C.chart p).symm x
    have eq : B y=(C.chart q).symm x := by simp [B,y]
    rw [←eq,affine_at B,origin]
    change A y k=(A y+t • (axis j : Fin d→K) : Fin d→K) k
    simp [axis,Pi.smul_apply,kj]

private theorem translate_hasse (c : Fin d→K) (b : Exponent d) (f : Poly (Fin d) K) :
    hasse b (shift c f)=shift c (hasse b f) := by
  have eq : expansion.toRingHom.comp (shift c).toRingEquiv.toRingHom =
      (map (shift c).toRingEquiv.toRingHom).comp (expansion (σ:=Fin d) (F:=K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [expansion,shift,algebraMap_eq]
    · intro j; simp [expansion,shift]; ring
  change coeff b (expansion (shift c f))=_
  rw [show expansion (shift c f)=_ from DFunLike.congr_fun eq f,RingHom.comp_apply,coeff_map]
  rfl

theorem shifted_nonzero_on_axis (j : Fin d) {b : Exponent d} (zero : b j=0)
    (m : ℕ) (t : K) (g : Poly (Fin d) K)
    (nz : coeff (b+Finsupp.single j m) (shift (t • axis j) g)≠0) :
    lineRestriction 0 (axis j) (hasse b g)≠0 := by
  have translate :
      (lineRestriction 0 (axis j)).comp (shift (t • axis j)).toRingEquiv.toRingHom =
      (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X+Polynomial.C t)).comp
        (lineRestriction 0 (axis j) : Poly (Fin d) K→+*Polynomial K) := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [lineRestriction,shift]
    · intro l
      by_cases h : l=j
      · subst l; simp [lineRestriction,shift,axis,Pi.smul_apply,add_comm]
      · simp [lineRestriction,shift,axis,Pi.smul_apply,h]
  intro impossible
  apply nz
  rw [←coefficient_on_axis j b zero m,translate_hasse]
  have eq := DFunLike.congr_fun translate (hasse b g)
  simp only [RingHom.comp_apply,impossible,map_zero] at eq
  change lineRestriction 0 (axis j) (shift (t • axis j) (hasse b g))=0 at eq
  rw [eq,Polynomial.coeff_zero]

end
end TightJoints.Structural
