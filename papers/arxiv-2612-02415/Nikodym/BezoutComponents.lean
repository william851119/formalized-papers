import Nikodym.BezoutFiltration
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! Simultaneously separating the distinct minimal components of an affine section
costs a bounded shift in the degree filtration. -/

open MvPolynomial
open scoped BigOperators
namespace Nikodym

variable {E : Type*} [Field E] {d : ℕ}

/-- For each component choose a polynomial which vanishes on every other component. -/
theorem component_separators (J : Ideal (GridPolynomial E d)) (C : Finset (Ideal (GridPolynomial E d)))
    (minimal : ∀ Q ∈ C, Q ∈ J.minimalPrimes) :
    ∃ g : C → GridPolynomial E d, (∀ P, g P ∉ P.val) ∧ (∀ P Q, P ≠ Q → g P ∈ Q.val) := by
  classical
  have prime (P : C) : P.val.IsPrime := J.minimalPrimes_isPrime (minimal P.val P.property)
  have single (P Q : C) : ∃ g : GridPolynomial E d, g ∉ P.val ∧ (P ≠ Q → g ∈ Q.val) := by
    by_cases eq : P = Q
    · exact ⟨1, (prime P).one_notMem, (fun h ↦ (h eq).elim)⟩
    · have nle : ¬ Q.val ≤ P.val := by
        intro le
        exact eq (Subtype.ext (le_antisymm ((minimal P.val P.property).2 (minimal Q.val Q.property).1 le) le))
      obtain ⟨g,hQ,hP⟩ := Set.not_subset.mp nle
      exact ⟨g,hP,fun _ ↦ hQ⟩
  choose a outside inside using single
  refine ⟨(fun P ↦ ∏ Q, a P Q), ?_, ?_⟩
  · intro P h
    letI := prime P
    obtain ⟨Q,_,bad⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact outside P Q bad
  · intro P Q ne
    letI := prime Q
    exact Ideal.IsPrime.prod_mem_iff.mpr ⟨Q, Finset.mem_univ _, inside P Q ne⟩

/-- The direct sum of the component filtration pieces embeds, after fixed shifts, into
the image of the ambient quotient in the product of the component coordinate rings. -/
theorem component_filtration (J : Ideal (GridPolynomial E d)) (C : Finset (Ideal (GridPolynomial E d)))
    (minimal : ∀ Q ∈ C, Q ∈ J.minimalPrimes) :
    ∃ M : ℕ, ∀ n, ∑ Q ∈ C, hilbertFunctionNat Q n ≤ hilbertFunctionNat J (n+M) := by
  classical
  obtain ⟨g,outside,inside⟩ := component_separators J C minimal
  let M := Finset.univ.sup (fun p : C ↦ (g p).totalDegree)
  refine ⟨M,fun n ↦ ?_⟩
  let A (p : C) := GridPolynomial E d ⧸ p.val
  let W (p : C) := boundedClasses p.val n
  let V := boundedClasses J (n+M)
  have le (p : C) : J ≤ p.val := (minimal p.val p.property).1.2
  let ρ (p : C) : (GridPolynomial E d ⧸ J) →ₐ[E] A p := Ideal.Quotient.factorₐ E (le p)
  let π : V →ₗ[E] (∀ p, A p) := LinearMap.pi (fun p ↦ (ρ p).toLinearMap.comp V.subtype)
  let γ (p : C) := Ideal.Quotient.mk p.val (g p)
  let μ : (∀ p, W p) →ₗ[E] (∀ p, A p) := LinearMap.pi fun p ↦
    (Algebra.lmul E (A p) (γ p)).comp ((W p).subtype.comp (LinearMap.proj p))
  have hi : Function.Injective μ := by
    intro x y h
    funext p
    letI : p.val.IsPrime := J.minimalPrimes_isPrime (minimal _ p.property)
    have nz : γ p ≠ 0 := fun he ↦ outside p (Ideal.Quotient.eq_zero_iff_mem.mp he)
    exact Subtype.ext (mul_left_cancel₀ nz (congrFun h p))
  have incl : LinearMap.range μ ≤ LinearMap.range π := by
    rintro _ ⟨w,rfl⟩
    choose f below repr using fun p : C ↦ (w p).property
    let a := ∑ p : C, g p*f p
    have deg : a.totalDegree ≤ n+M := by
      apply totalDegree_finsetSum_le
      intro p _
      have hg : (g p).totalDegree ≤ M := Finset.le_sup (f:=fun p : C ↦ (g p).totalDegree) (Finset.mem_univ p)
      have hf := (mem_restrictTotalDegree ..).mp (below p)
      exact (totalDegree_mul ..).trans (by omega)
    refine ⟨⟨Ideal.Quotient.mk J a,a,(mem_restrictTotalDegree ..).mpr deg,rfl⟩,?_⟩
    funext p
    change Ideal.Quotient.mk p.val a = γ p*(w p).val
    rw [show Ideal.Quotient.mk p.val a = ∑ q : C, (Ideal.Quotient.mk p.val (g q))*(Ideal.Quotient.mk p.val (f q)) by
      simp only [a,map_sum,map_mul]]
    rw [Finset.sum_eq_single p]
    · exact congrArg (γ p * ·) (repr p)
    · intro q _ ne
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (inside q p ne),zero_mul]
    · simp
  letI : Module.Finite E V := by dsimp [V,boundedClasses]; infer_instance
  letI (p : C) : Module.Finite E (W p) := by dsimp [W,boundedClasses]; infer_instance
  letI : Module.Finite E (LinearMap.range π) := Module.Finite.range π
  have rank := (Submodule.finrank_mono incl).trans π.finrank_range_le
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi_fintype] at rank
  rwa [← Finset.sum_coe_sort C]

end Nikodym
