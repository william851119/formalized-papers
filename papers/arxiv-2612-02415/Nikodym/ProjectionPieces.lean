import Nikodym.ProjectionRank
import Nikodym.ProjectionFields

/-! The decomposition by powers of the coordinate used for projection. -/

namespace Nikodym
open MvPolynomial
open scoped Classical
noncomputable section
variable {E L : Type*} [Field E] [Field L] [Algebra E L] {d : ℕ}

def projectionSum (u : Fin d → L) (z : L) (n : ℕ) :
    (∀ i : Fin (n+1), boundedImage (aeval (R := E) u) i.val) →ₗ[E] L :=
  ∑ i : Fin (n+1), (Algebra.lmul E L (z^i.val)).comp
    ((boundedImage (aeval (R := E) u) i.val).subtype.comp (LinearMap.proj i))

theorem projectionSum_apply (u : Fin d → L) (z : L) (n : ℕ)
    (w : ∀ i : Fin (n+1), boundedImage (aeval (R := E) u) i.val) :
    projectionSum u z n w = ∑ i, z^i.val * (w i).val := by
  simp [projectionSum, LinearMap.sum_apply]

private theorem one_piece_mem (u : Fin d → L) (z : L) (n : ℕ) (i : Fin (n+1))
    (a : boundedImage (aeval (R := E) u) i.val) :
    z^i.val * a.val ∈ LinearMap.range (projectionSum (E := E) u z n) := by
  refine ⟨Pi.single i a, ?_⟩
  rw [projectionSum_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    simp [Pi.single_eq_of_ne hbi]
  · simp

theorem projectionSum_range (x : Fin d → L) (p : Fin d → E) (j : Fin d)
    (hz : x j - algebraMap E L (p j) ≠ 0) (n : ℕ) :
    (projectionSum (E := E) (fun i => (x i-algebraMap E L (p i))/(x j-algebraMap E L (p j)))
      (x j-algebraMap E L (p j)) n).range = boundedImage (aeval (R := E) x) n := by
  let y := fun i => x i-algebraMap E L (p i)
  let z := y j
  let u := fun i => y i/z
  let A := boundedImage (aeval (R := E) x) n
  let T := projectionSum (E := E) u z n
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    rw [projectionSum_apply]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨f,df,ef⟩ := (w i).property
    have df' := (mem_restrictTotalDegree ..).mp df
    refine ⟨projectionLift p j i f, (mem_restrictTotalDegree ..).mpr ((projectionLift_degree p j i f df').trans (by omega)), ?_⟩
    exact (eval_projectionLift x p j hz i f df').trans (congrArg (z^i.val * ·) ef)
  · rintro _ ⟨f,df,rfl⟩
    obtain ⟨g,dg,eg⟩ := centered_expansion p f
    change aeval x f ∈ T.range
    rw [eg, map_sum]
    apply Submodule.sum_mem
    intro m hm
    have dm : m.degree ≤ n := (le_totalDegree hm).trans (dg.trans ((mem_restrictTotalDegree ..).mp df))
    let i : Fin (n+1) := ⟨m.degree, by omega⟩
    let a : boundedImage (aeval (R := E) u) i.val := ⟨aeval u (monomial m (coeff m g)),
      monomial m (coeff m g), (mem_restrictTotalDegree ..).mpr (totalDegree_monomial_le ..), rfl⟩
    have ha := one_piece_mem u z n i a
    have expn : centerProduct y m = centerProduct u m * z^m.degree := by
      rw [centerProduct, centerProduct, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro l _
      rw [← mul_pow, div_mul_cancel₀ _ hz]
    have eqn : aeval x (C (coeff m g)*centerProduct (centered p) m) = z^i.val * a.val := by
      simp only [a, i, map_mul, map_prod, map_pow, aeval_monomial, aeval_C, centered, centerProduct, map_sub, aeval_X,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      change _ * centerProduct y m = _ * (_ * centerProduct u m)
      rw [expn]
      ring
    exact eqn ▸ ha

theorem projectionSum_injective (F : IntermediateField E L) (u : Fin d → L) (hu : ∀ i, u i ∈ F)
    (z : L) (hz : Transcendental F z) (n : ℕ) :
    Function.Injective (projectionSum (E := E) u z n) := by
  have hu' (f : GridPolynomial E d) : aeval u f ∈ F := by
    let v : Fin d → F := fun i => ⟨u i, hu i⟩
    have eqv : F.val.comp (aeval (R := E) v) = aeval u := by ext i; simp [v]
    exact (DFunLike.congr_fun eqv f) ▸ (aeval v f).property
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have hmem (i : Fin (n+1)) : (w i).val ∈ F := by obtain ⟨f,_,hf⟩ := (w i).property; exact hf ▸ hu' f
  let a : Fin (n+1) → F := fun i => ⟨(w i).val, hmem i⟩
  have ind := (projection_powers_independent F z hz).comp (Fin.val : Fin (n+1) → ℕ) Fin.val_injective
  have eqv : ∑ i, a i • ((fun k : ℕ => z^k) ∘ Fin.val) i = 0 := by
    rw [projectionSum_apply] at hw
    simpa only [Function.comp_apply, IntermediateField.smul_def, smul_eq_mul, mul_comm, a] using hw
  have zero := Fintype.linearIndependent_iff.mp ind a eqv
  funext i
  exact Subtype.ext (congrArg (fun a : F => (a : L)) (zero i))

variable (I : Ideal (GridPolynomial E d)) (ι : (GridPolynomial E d ⧸ I) →ₐ[E] L)

theorem kernel_ambientCoordinates (hi : Function.Injective ι) :
    RingHom.ker (aeval (R := E) (ambientCoordinates I ι)) = I := by
  ext f
  rw [RingHom.mem_ker, eval_ambientCoordinates]
  change ι (Ideal.Quotient.mk I f) = 0 ↔ _
  rw [← map_zero ι, hi.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem finrank_projection_source (u : Fin d → L) (n : ℕ) :
    Module.finrank E (∀ i : Fin (n+1), boundedImage (aeval (R := E) u) i.val) =
      ∑ i ∈ Finset.range (n+1), hilbertFunctionNat (RingHom.ker (aeval (R := E) u)) i := by
  haveI (i : Fin (n+1)) : Module.Finite E (boundedImage (aeval (R := E) u) i.val) := by unfold boundedImage; infer_instance
  rw [Module.finrank_pi_fintype, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => finrank_boundedImage _ _

theorem hilbert_projection_sum_le (hi : Function.Injective ι) (p : Fin d → E) (j : Fin d)
    (hz : centeredFraction I ι p j ≠ 0) (n : ℕ) :
    hilbertFunctionNat I n ≤ ∑ i ∈ Finset.range (n+1), hilbertFunctionNat (projectedIdeal I ι p j) i := by
  let u := projectionCoordinates I ι p j
  let T := projectionSum (E := E) u (centeredFraction I ι p j) n
  haveI (i : Fin (n+1)) : Module.Finite E (boundedImage (aeval (R := E) u) i.val) := by unfold boundedImage; infer_instance
  have h := T.finrank_range_le
  rw [finrank_projection_source] at h
  have he : T.range = _ := projectionSum_range (ambientCoordinates I ι) p j hz n
  rw [he, finrank_boundedImage, kernel_ambientCoordinates I ι hi] at h
  exact h

theorem hilbert_projection_sum_eq (hi : Function.Injective ι) (p : Fin d → E) (j : Fin d)
    (hz : centeredFraction I ι p j ≠ 0) (n : ℕ) (F : IntermediateField E L)
    (hu : ∀ i, projectionCoordinates I ι p j i ∈ F) (trans : Transcendental F (centeredFraction I ι p j)) :
    hilbertFunctionNat I n = ∑ i ∈ Finset.range (n+1), hilbertFunctionNat (projectedIdeal I ι p j) i := by
  have h := LinearMap.finrank_range_of_inj (projectionSum_injective F (projectionCoordinates I ι p j) hu _ trans n)
  rw [finrank_projection_source] at h
  have hr : (projectionSum (E := E) (projectionCoordinates I ι p j) (centeredFraction I ι p j) n).range =
    boundedImage (aeval (R := E) (ambientCoordinates I ι)) n := projectionSum_range _ _ _ hz _
  rw [hr, finrank_boundedImage, kernel_ambientCoordinates I ι hi] at h
  exact h

end
end Nikodym
