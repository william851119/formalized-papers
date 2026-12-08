import TightJoints.Curves.Basic
import KKEntropy.Joints.Coordinates

namespace TightJoints.Curves

open Module MvPolynomial Finset KKEntropy.Joints
noncomputable section
variable {d : ℕ} {K : Type*} [Field K]
abbrev Chart (d : ℕ) (K : Type*) [Field K] := Point d K ≃ᵃ[K] Point d K

theorem chart_X (A : Chart d K) (j : Fin d) :
    pull A (X j) = MvPolynomial.C (A 0 j) + ∑ i, MvPolynomial.C (A.linear (axis i) j) * X i := by
  apply MvPolynomial.aeval_X

theorem chart_linear_combination (A : Chart d K) (v : Point d K) (j : Fin d) :
    ∑ i, v i * A.linear (axis i) j = A.linear v j := by
  have eq : ∑ i, v i • (axis i : Point d K) = v := by
    funext k
    simp [axis, Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    congrArg (fun z => A.linear z j) eq

theorem chart_eval (A : Chart d K) (q : Point d K) (f : Ambient d K) :
    eval q (pull A f) = eval (A q) f := by
  suffices (eval q).comp (pull A).toRingEquiv.toRingHom = eval (A q) from DFunLike.congr_fun this f
  apply MvPolynomial.ringHom_ext
  · intro c; change eval q (pull A (MvPolynomial.C c)) = _
    rw [show pull A (MvPolynomial.C c) = MvPolynomial.C c from (pull A).commutes c]
    simp
  · intro j
    change eval q (pull A (X j)) = (eval (A q)) (X j)
    rw [chart_X]
    simp only [map_add, eval_C, map_sum, map_mul, eval_X]
    conv_lhs => enter [2, 2, i]; rw [mul_comm]
    rw [chart_linear_combination]
    have eq := congrFun (A.map_vadd (0 : Point d K) q) j
    simpa [add_comm] using eq.symm

theorem chart_symm (A : Chart d K) : (pull A).symm = pull A.symm := rfl

namespace Curve

variable (C : Curve d K)

private theorem filtered_equiv (A : Chart d K) (n : ℕ) :
    let e := pull A
    let J := C.ideal.map e.toRingEquiv.toRingHom
    finrank K (filteredRing J n) = finrank K (filteredRing C.ideal n) := by
  let e := pull A
  let J := C.ideal.map e.toRingEquiv.toRingHom
  let E := Ideal.quotientEquivAlg C.ideal J e rfl
  have mem (f : Ambient d K) : f.totalDegree ≤ n → (e f).totalDegree ≤ n :=
    (degree_pull A f).trans
  have eq : (filteredRing C.ideal n).map E.toLinearEquiv.toLinearMap = filteredRing J n := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact Submodule.mem_map.mpr ⟨e f, (mem_restrictTotalDegree _ _ _).mpr
        (mem f ((mem_restrictTotalDegree _ _ _).mp hf)), rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      let f := e.symm g
      have low : f.totalDegree ≤ n := (degree_pull A.symm g).trans ((mem_restrictTotalDegree _ _ _).mp hg)
      refine Submodule.mem_map.mpr ⟨C.restrict f, C.mem_filtered low, ?_⟩
      change Ideal.Quotient.mk J (e (e.symm g)) = Ideal.Quotient.mk J g
      rw [e.apply_symm_apply]
  change finrank K (filteredRing J n) = _
  rw [← eq, LinearEquiv.finrank_map_eq]

/-- Pull back a curve by an affine change of coordinates. Its coordinate
ideal remains prime and its intrinsic degree stays the same. -/
def pullback (A : Chart d K) : Curve d K where
  ideal := C.ideal.map (pull A).toRingEquiv.toRingHom
  prime := by
    let e := (pull A).toRingEquiv
    exact (Ideal.map_comap_of_equiv (I := C.ideal) e).symm ▸ C.prime.comap e.symm
  degree := C.degree
  positive := C.positive
  hilbert := by
    obtain ⟨b, n₀, h⟩ := C.hilbert
    exact ⟨b, n₀, fun n hn => by rw [C.filtered_equiv A n]; exact h n hn⟩

theorem pullback_mem (A : Chart d K) (f : Ambient d K) :
    pull A f ∈ (C.pullback A).ideal ↔ f ∈ C.ideal :=
  Ideal.apply_mem_of_equiv_iff (f := (pull A).toRingEquiv) (I := C.ideal) (x := f)

theorem pullback_on (A : Chart d K) (q : Point d K) :
    (C.pullback A).On q ↔ C.On (A q) := by
  constructor
  · intro h f hf; rw [← chart_eval A q]; exact h _ ((C.pullback_mem A f).mpr hf)
  · intro h g hg
    obtain ⟨f, rfl⟩ := (pull A).surjective g
    rw [chart_eval]; exact h f ((C.pullback_mem A f).mp hg)

end Curve
end
end TightJoints.Curves
