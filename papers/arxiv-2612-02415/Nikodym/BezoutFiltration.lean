import Nikodym.Hilbert

/-! Multiplication by the cutting polynomial in the filtered coordinate ring. -/

open MvPolynomial
namespace Nikodym

variable {E : Type*} [Field E] {d : ℕ}

theorem hypersurface_filtration (I : Ideal (GridPolynomial E d)) [I.IsPrime]
    (f : GridPolynomial E d) (hf : f ∉ I) (n : ℕ) :
    hilbertFunctionNat (I ⊔ Ideal.span {f}) (n+f.totalDegree) + hilbertFunctionNat I n ≤
      hilbertFunctionNat I (n+f.totalDegree) := by
  classical
  let J := I ⊔ Ideal.span {f}
  let m := n+f.totalDegree
  let ρ := Ideal.Quotient.factorₐ E (show I ≤ J from le_sup_left)
  let V := boundedClasses I m
  let W := boundedClasses I n
  let U := boundedClasses J m
  let π : V →ₗ[E] (GridPolynomial E d ⧸ J) := ρ.toLinearMap.comp V.subtype
  have output : LinearMap.range π = U := by
    ext x
    constructor
    · rintro ⟨⟨_,g,hg,rfl⟩,rfl⟩
      exact ⟨g,hg,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨Ideal.Quotient.mk I g,g,hg,rfl⟩,rfl⟩
  let a := Ideal.Quotient.mk I f
  have ha : a ≠ 0 := fun h ↦ hf (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let μ := (Algebra.lmul E (GridPolynomial E d ⧸ I) a).comp W.subtype
  have inside (w : W) : μ w ∈ V := by
    obtain ⟨_,g,hg,rfl⟩ := w
    refine ⟨f*g, (mem_restrictTotalDegree ..).mpr ((totalDegree_mul ..).trans ?_), ?_⟩
    · have := (mem_restrictTotalDegree ..).mp hg
      dsimp [m]
      omega
    · exact map_mul (Ideal.Quotient.mk I) _ _
  let L := μ.codRestrict V inside
  have hi : Function.Injective L := by
    intro x y h
    exact Subtype.ext (mul_left_cancel₀ ha (congrArg Subtype.val h))
  have fzero : Ideal.Quotient.mk J f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f)))
  have ker : LinearMap.range L ≤ LinearMap.ker π := by
    rintro _ ⟨w,rfl⟩
    change ρ (a*w.val) = 0
    rw [map_mul,show ρ a=0 from fzero,zero_mul]
  letI : Module.Finite E V := by dsimp [V,boundedClasses]; infer_instance
  have mulrank := Submodule.finrank_mono ker
  rw [LinearMap.finrank_range_of_inj hi] at mulrank
  have rank := π.finrank_range_add_finrank_ker
  rw [output] at rank
  change Module.finrank E U + Module.finrank E W ≤ Module.finrank E V
  omega

end Nikodym
