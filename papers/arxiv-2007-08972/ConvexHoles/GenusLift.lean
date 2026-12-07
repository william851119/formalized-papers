import ConvexHoles.RiemannApproximation

namespace ConvexHoles
open Finset Module Submodule WithZero
open scoped WithZero
noncomputable section

variable {P P' K L : Type*} [Field K] [Field L] [Algebra BitField K] [Algebra BitField L]

/-- The divisor controlling the coefficient b of z. At every simple
pole, including the distinguished one Q, two zeros absorb the pole
of z of order three in the quadratic extension. -/
def coefficientDivisor [DecidableEq P] (Q : P) (M : ℕ) (S : Finset P) : P →₀ ℤ :=
  Finsupp.single Q (M:ℤ) - ∑ p∈insert Q S,Finsupp.single p (2:ℤ)

private theorem coefficientDivisor_apply [DecidableEq P] (Q : P) (M : ℕ) (S : Finset P) (p : P) :
    coefficientDivisor Q M S p = (if p=Q then (M:ℤ) else 0) - (if p∈insert Q S then 2 else 0) := by
  classical
  simp [coefficientDivisor,Finsupp.finset_sum_apply,Finsupp.single_apply,eq_comm]

theorem coefficientDivisor_degree [DecidableEq P] (degree : P → ℕ) (Q : P) (rq : degree Q=1)
    (M : ℕ) (S : Finset P) (outside : Q∉S) :
    divisorDegree degree (coefficientDivisor Q M S)=(M:ℤ)-2*(1+∑ p∈S,(degree p:ℤ)) := by
  classical
  simp only [coefficientDivisor,map_sub,map_sum]
  have single (p : P) (a : ℤ) : divisorDegree degree (Finsupp.single p a)=(degree p:ℤ)*a := by
    simp [divisorDegree,Finsupp.liftAddHom_apply]
  simp [single,rq,outside,←sum_mul]
  ring

/-- Local geometry of the quadratic step. Regular finite places have
integral z; at an apparent pole an explicit base-field shift makes z
integral. The finite simple-pole set excludes Q. -/
structure StepLocalBounds (E : K →+* L) (z : L) (v : P → Valuation K ℤᵐ⁰)
    (w : P' → Valuation L ℤᵐ⁰) (parent : P' → P) (Q : P) (Q' : P') (S C : Finset P) where
  e : P' → ℕ
  restrict : ∀ q a,w q (E a)=(v (parent q) a)^(e q)
  unique_over_infty : ∀ q,parent q=Q ↔ q=Q'
  infinity_index : e Q'=2
  infinity_pole : w Q' z≤exp (3:ℤ)
  simple_index : ∀ q,parent q∈S → e q=2
  simple_pole : ∀ q,parent q∈S → w q z≤exp (3:ℤ)
  shift : P → K
  shifted_integral : ∀ q,parent q∈C → w q (z-E (shift (parent q)))≤1
  regular : ∀ q,parent q≠Q → parent q∉S → parent q∉C → w q z≤1

/-- Every b in L(MQ−2Q−2ΣS) is the root coefficient of some a+bz
in L′(2M Q′). This provides the rank lower bound independently of
the different or of Riemann–Hurwitz. -/
theorem lift_root_coefficient [DecidableEq P] (v : P → Valuation K ℤᵐ⁰)
    (w : P' → Valuation L ℤᵐ⁰) (degree : P → ℕ) (g : ℕ)
    [∀ D,FiniteDimensional BitField (divisorSpace v D)]
    (rr : ∀ D,2*(g:ℤ)-1≤divisorDegree degree D →
      (finrank BitField (divisorSpace v D):ℤ)=divisorDegree degree D+1-g)
    (finitePoles : ∀ f : K,∃ D : P →₀ ℤ,0≤D ∧ f∈divisorSpace v D)
    (E : K →+* L) (z : L) (parent : P' → P) (Q : P) (Q' : P') (rational : degree Q=1)
    (S C : Finset P) (separate : Disjoint S C) (away : Q∉C)
    (localB : StepLocalBounds E z v w parent Q Q' S C)
    (M : ℕ) (large : 2*(g:ℤ)-1≤M) {b : K} (hb : b∈divisorSpace v (coefficientDivisor Q M S)) :
    ∃ a : K,E a+E b*z∈divisorSpace w (Finsupp.single Q' (2*(M:ℤ))) := by
  classical
  let D := Finsupp.single Q (M:ℤ)
  have eff : 0≤D := by intro p; by_cases h : p=Q <;> simp [D,Finsupp.single_apply,h]
  have d0 : divisorDegree degree D=(M:ℤ) := by simp [D,divisorDegree,Finsupp.liftAddHom_apply,rational]
  obtain ⟨a,atC,other⟩ := prescribe_principal_parts v degree g rr finitePoles D eff (by rwa [d0])
    C (fun p hp => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hp away)) (fun p => -(b*localB.shift p))
  refine ⟨a,?_⟩
  intro q
  have bval := hb (parent q)
  rw [coefficientDivisor_apply] at bval
  have power (f : K) (d : ℤ) (h : v (parent q) f≤exp d) :
      w q (E f)≤exp ((localB.e q:ℤ)*d) := by
    rw [localB.restrict,←nsmul_eq_mul,exp_nsmul]
    exact pow_le_pow_left₀ zero_le' h _
  by_cases atQ : parent q=Q
  · have eq : q=Q' := (localB.unique_over_infty q).mp atQ
    have index : localB.e q=2 := eq ▸ localB.infinity_index
    have z3 : w q z≤exp (3:ℤ) := eq ▸ localB.infinity_pole
    have ha := other (parent q) (atQ ▸ away)
    simp [atQ,D] at ha bval
    simp only [eq,Finsupp.single_eq_same] at ⊢
    rw [←eq]
    apply ((w q).map_add ..).trans
    apply max_le
    · simpa [index] using power a M (by simpa [atQ] using ha)
    · rw [map_mul]
      have bz := mul_le_mul' (power b ((M:ℤ)-2) (by simpa [atQ] using bval)) z3
      rw [index,←exp_add] at bz
      exact bz.trans (exp_le_exp.mpr (by push_cast; omega))
  · have notQ : q≠Q' := fun bad => atQ ((localB.unique_over_infty q).mpr bad)
    rw [Finsupp.single_eq_of_ne notQ,exp_zero]
    by_cases sc : parent q∈S
    · have ha := other (parent q) (Finset.disjoint_left.mp separate sc)
      have a1 : v (parent q) a≤1 := by simpa [D,Finsupp.single_eq_of_ne atQ] using ha
      have b2 : v (parent q) b≤exp (-2:ℤ) := by simpa [atQ,sc] using bval
      apply ((w q).map_add ..).trans
      apply max_le
      · simpa using power a 0 (by simpa using a1)
      · rw [map_mul]
        have bz := mul_le_mul' (power b (-2) b2) (localB.simple_pole q sc)
        rw [localB.simple_index q sc,←exp_add] at bz
        exact bz.trans (by rw [←exp_zero (M:=ℤ),exp_le_exp]; decide)
    · have b1 : v (parent q) b≤1 := by simpa [atQ,sc] using bval
      have b1' : w q (E b)≤1 := by simpa using power b 0 (by simpa using b1)
      by_cases cc : parent q∈C
      · have good := atC (parent q) cc
        have reg : v (parent q) (a+b*localB.shift (parent q))≤1 := by
          rw [show -(b*localB.shift (parent q))-a= -(a+b*localB.shift (parent q)) by ring,
            (v (parent q)).map_neg] at good
          exact good
        rw [show E a+E b*z=E (a+b*localB.shift (parent q))+E b*(z-E (localB.shift (parent q))) by
          rw [map_add,map_mul]; ring]
        have integral : w q (E (a+b*localB.shift (parent q)))≤1 := by
          simpa only [mul_zero,exp_zero] using power _ 0 (by simpa only [exp_zero] using reg)
        exact ((w q).map_add ..).trans (max_le (by simpa only [map_add,map_mul] using integral)
          (by rw [map_mul]; simpa using mul_le_mul' b1' (localB.shifted_integral q cc)))
      · have ha := other (parent q) cc
        have a1 : v (parent q) a≤1 := by simpa [D,Finsupp.single_eq_of_ne atQ] using ha
        exact ((w q).map_add ..).trans (max_le (by simpa using power a 0 (by simpa using a1))
          (by rw [map_mul]; simpa using mul_le_mul' b1' (localB.regular q atQ sc cc)))

end
end ConvexHoles
