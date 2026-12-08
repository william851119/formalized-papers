import TightJoints.Curves.ParametricTangent
import TightJoints.Varieties.Joints
import Mathlib.Algebra.Polynomial.Basis

namespace TightJoints.Varieties.Incidence
open Curves MvPolynomial Finset Module
open scoped Classical
noncomputable section

def coords (b : ℕ) : Fin 2→Polynomial ℚ := ![Polynomial.X,Polynomial.X^b]
def restrictCurve (b : ℕ) : Ambient 2 ℚ →ₐ[ℚ] Polynomial ℚ := aeval (coords b)
def curveIdeal (b : ℕ) := RingHom.ker (restrictCurve b)

theorem surjective (b : ℕ) : Function.Surjective (restrictCurve b) := by
  let ψ : Polynomial ℚ→ₐ[ℚ] Ambient 2 ℚ := Polynomial.aeval (X 0)
  have eq : (restrictCurve b).comp ψ=AlgHom.id ℚ _ := by ext; simp [ψ,restrictCurve,coords]
  exact fun f=>⟨ψ f,DFunLike.congr_fun eq f⟩

private theorem monomial_value (b : ℕ) (e : Fin 2→₀ℕ) (v : ℚ) :
    restrictCurve b (monomial e v)=v • (Polynomial.X^(e 0+b*e 1)) := by
  rw [restrictCurve,aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,
    Polynomial.smul_eq_C_mul,Polynomial.algebraMap_eq,coords]
  simp [pow_add,pow_mul]

/-- The degree-n piece of the coordinate ring has one basis monomial for
each exponent i+bj attained with i+j at most n. -/
theorem graph_hilbert (b n : ℕ) (E : Finset ℕ)
    (exps : ∀u,u∈E ↔ ∃i j, i+j≤n ∧ i+b*j=u) :
    finrank ℚ (filteredRing (curveIdeal b) n)=E.card := by
  let eqv := Ideal.quotientKerAlgEquivOfSurjective (surjective b)
  let f (i : E) := (Polynomial.X:Polynomial ℚ)^i.val
  let U := Submodule.span ℚ (Set.range f)
  have image : (filteredRing (curveIdeal b) n).map eqv.toLinearEquiv.toLinearMap=U := by
    apply le_antisymm
    · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
      change restrictCurve b p∈U
      nth_rw 1 [p.as_sum,map_sum]
      apply Submodule.sum_mem
      intro e he
      rw [monomial_value]
      apply Submodule.smul_mem
      have le := (le_totalDegree he).trans ((mem_restrictTotalDegree ..).mp hp)
      rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at le
      exact Submodule.subset_span ⟨⟨_,(exps _).mpr ⟨e 0,e 1,le,rfl⟩⟩,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      obtain ⟨i,j,le,eq⟩ := (exps u.val).mp u.property
      let p : Ambient 2 ℚ := X 0 ^ i * X 1 ^ j
      have deg : p.totalDegree≤n := (totalDegree_mul ..).trans <| (Nat.add_le_add
        ((totalDegree_pow ..).trans_eq (by rw [totalDegree_X,mul_one]))
        ((totalDegree_pow ..).trans_eq (by rw [totalDegree_X,mul_one]))).trans le
      refine ⟨Ideal.Quotient.mk _ p,⟨p,(mem_restrictTotalDegree ..).mpr deg,rfl⟩,?_⟩
      change restrictCurve b p=Polynomial.X^u.val
      simp [restrictCurve,p,coords,←eq,pow_add,pow_mul]
  have ind : LinearIndependent ℚ f := by
    simpa only [f,Function.comp_def,Polynomial.coe_basisMonomials,Polynomial.monomial_one_right_eq_X_pow] using
      ((Polynomial.basisMonomials ℚ).linearIndependent.comp (fun i : E=>i.val) Subtype.val_injective)
  have dim : finrank ℚ U=Fintype.card E := finrank_span_eq_card ind
  rw [←image,LinearEquiv.finrank_map_eq,Fintype.card_coe] at dim
  exact dim

theorem cubic_hilbert (n : ℕ) (hn : 0<n) : finrank ℚ (filteredRing (curveIdeal 3) n)=3*n := by
  let E := (range (3*n+1)).erase (3*n-1)
  have mem : 3*n-1∈range (3*n+1) := mem_range.mpr (by omega)
  rw [graph_hilbert 3 n E,show E.card=3*n by simp [E,card_erase_of_mem mem]]
  intro u
  simp only [E,mem_erase,mem_range]
  constructor
  · rintro ⟨dif,le⟩
    exact ⟨u%3,u/3,by omega,by omega⟩
  · rintro ⟨i,j,sum,eq⟩
    omega

theorem line_hilbert (n : ℕ) : finrank ℚ (filteredRing (curveIdeal 1) n)=n+1 := by
  rw [graph_hilbert 1 n (range (n+1)),card_range]
  intro u
  simp only [mem_range,one_mul]
  exact ⟨fun h => ⟨u,0,by omega,by omega⟩,fun ⟨_,_,_,_⟩ => by omega⟩

def graph (b : ℕ) (valid : b=1 ∨ b=3) : Variety ℚ 2 where
  ideal := curveIdeal b
  prime := RingHom.ker_isPrime _
  dim := 1
  degree := b
  positive := by omega
  hilbert := by
    rcases valid with rfl|rfl
    · refine ⟨fun _=>1,0,fun n _ => ?_⟩
      simp [line_hilbert]
    · refine ⟨fun _=>0,1,fun n hn => ?_⟩
      simp [cubic_hilbert n hn]

theorem graph_smooth (b : ℕ) (valid) (p) (h : (graph b valid).On p) : (graph b valid).SmoothAt p h := by
  let V := graph b valid
  let eqv : V.Ring≃ₐ[ℚ] Polynomial ℚ := Ideal.quotientKerAlgEquivOfSurjective (surjective b)
  letI : Algebra.Smooth ℚ (MvPolynomial (Fin 1) ℚ) := {}
  letI : Algebra.Smooth ℚ V.Ring := Algebra.Smooth.of_equiv ((uniqueAlgEquiv ℚ (Fin 1)).trans eqv.symm)
  letI : Algebra.Smooth V.Ring (Localization.Away (1:V.Ring)) := Algebra.Smooth.of_isLocalization_Away 1
  exact ⟨1,by simp,Algebra.Smooth.comp ℚ V.Ring _⟩

theorem graph_on (b : ℕ) (valid) (t : ℚ) : (graph b valid).On ![t,t^b] := by
  intro f h
  change aeval (coords b) f=0 at h
  have val := evaluate_parameter (coords b) t f
  rw [h,Polynomial.eval_zero] at val
  have v : (fun i=>(coords b i).eval t)=![t,t^b] := by funext i; fin_cases i <;> simp [coords]
  simpa only [v] using val.symm

theorem graph_tangent (b : ℕ) (valid) (t : ℚ) :
    ![(1:ℚ),b*t^(b-1)]∈(graph b valid).tangent ![t,t^b] := by
  intro f hf
  change aeval (coords b) f=0 at hf
  have eq := congrArg (Polynomial.eval t) (derivative_parameter (coords b) f)
  simp only [hf,map_zero,Polynomial.eval_zero,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    evaluate_parameter] at eq
  have v : (fun i=>(coords b i).eval t)=![t,t^b] := by funext i; fin_cases i <;> simp [coords]
  have w : (fun i=>(coords b i).derivative.eval t)=![(1:ℚ),b*t^(b-1)] := by
    funext i; fin_cases i <;> simp [coords,Polynomial.derivative_X_pow]
  simpa only [←v,←w] using eq.symm

end
end TightJoints.Varieties.Incidence
