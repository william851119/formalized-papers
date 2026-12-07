import ConvexHoles.TowerZeroBranches
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

namespace ConvexHoles.Tower
open Polynomial WithZero
open scoped WithZero
noncomputable section

private abbrev R := RatFunc BitField
private abbrev B := Polynomial BitField
private abbrev var : R := RatFunc.X

private theorem trivial (v : Valuation R ℤᵐ⁰) (c : BitField) (h : c≠0) :
    v (RatFunc.C c)=1 := by
  have eq : c=1 := (by decide : ∀ c : BitField,c≠0 → c=1) c h
  simp [eq]

private local instance (v : Valuation R ℤᵐ⁰) : v.IsTrivialOn BitField := ⟨trivial v⟩

private theorem trailing (v : Valuation R ℤᵐ⁰) (small : v var<1) (p : B) (nonzero : p≠0) :
    v (p:R)=(v var)^p.natTrailingDegree := by
  classical
  let j := p.natTrailingDegree
  have member : j∈p.support := p.natTrailingDegree_mem_support_of_nonzero nonzero
  let term (i : ℕ) := (monomial i (p.coeff i) : B)
  have wt (i : ℕ) (hi : i∈p.support) : v (term i:R)=(v var)^i :=
    Polynomial.valuation_monomial_eq_valuation_X_pow BitField (v:=v) _ (mem_support_iff.mp hi)
  have sum : (p:R)=∑ i∈p.support,(term i:R) := by
    simpa only [RatFunc.coePolynomial,map_sum] using congrArg (algebraMap B R) p.as_sum_support
  rw [sum,←wt j member]
  apply v.map_sum_eq_of_lt member
  intro i hi
  obtain ⟨inside,away⟩ := Finset.mem_sdiff.mp hi
  have ne : i≠j := by simpa using away
  rw [wt i inside,wt j member]
  exact pow_lt_pow_right_of_lt_one₀ ((v.pos_iff).mpr RatFunc.X_ne_zero) small
    (lt_of_le_of_ne (p.natTrailingDegree_le_of_mem_supp i inside) ne.symm)

private theorem rational_order (v : Valuation R ℤᵐ⁰) (d : B → ℕ)
    (poly : ∀ p : B,p≠0 → v (p:R)=(v var)^(d p)) {x : R} (nz : x≠0) :
    log (v x)=((d x.num:ℤ)-d x.denom)*log (v var) := by
  have xn := x.num_ne_zero nz
  have xd := x.denom_ne_zero
  have nv : v var≠0 := v.ne_zero_iff.mpr RatFunc.X_ne_zero
  calc
    log (v x)=log (v ((x.num:R)/(x.denom:R))) := congrArg (fun f => log (v f)) x.num_div_denom.symm
    _ = _ := by rw [map_div₀,poly _ xn,poly _ xd,log_div (pow_ne_zero _ nv) (pow_ne_zero _ nv),log_pow,log_pow]; simp [nsmul_eq_mul,sub_mul]

private theorem determine_order (v : Valuation R ℤᵐ⁰) (onto : Function.Surjective v)
    (d : B → ℕ) (poly : ∀ p : B,p≠0 → v (p:R)=(v var)^(d p)) :
    log (v var)=1 ∨ log (v var)= -1 := by
  obtain ⟨x,hx⟩ := onto (exp (1:ℤ))
  have nz : x≠0 := fun h => exp_ne_zero (hx.symm.trans (h ▸ map_zero v))
  have eq := rational_order v d poly nz
  rw [hx,log_exp,mul_comm] at eq
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_,eq⟩)

private theorem rational_order_ext (v w : Valuation R ℤᵐ⁰) (d : B → ℕ)
    (a : ∀ p : B,p≠0 → v (p:R)=(v var)^(d p)) (b : ∀ p : B,p≠0 → w (p:R)=(w var)^(d p))
    (eq : log (v var)=log (w var)) : v=w := by
  ext x
  by_cases nz : x=0
  · simp [nz]
  · rw [←exp_log ((v.ne_zero_iff).mpr nz),←exp_log ((w.ne_zero_iff).mpr nz),rational_order v d a nz,
      rational_order w d b nz,eq]

/-- Every normalized rational-axis valuation at which X has a pole is
the rational infinity place. -/
theorem rational_pole_unique (v : Valuation R ℤᵐ⁰) (onto : Function.Surjective v) (pole : 1<v var) :
    v=base.infinity := by
  have above : 0<log (v var) := by simpa using (log_lt_log one_ne_zero (v.ne_zero_iff.mpr RatFunc.X_ne_zero)).mpr pole
  let d (p : B) := p.natDegree
  have h {p : B} (nz : p≠0) := Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X BitField pole nz
  have inf : base.infinity var=exp (1:ℤ) := base.simple
  have g : 1<base.infinity var := by rw [inf,←exp_zero (M:=ℤ),exp_lt_exp]; decide
  have i := determine_order v onto d (fun p nz => h nz)
  apply rational_order_ext v base.infinity d (fun p nz => h nz)
    (fun p nz => Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X BitField g nz)
  have infLog : log (base.infinity var)=1 := (congrArg log inf).trans (log_exp _)
  exact (show log (v var)=1 by omega).trans infLog.symm

/-- Every normalized rational-axis valuation where X vanishes gives the
same simple zero; in particular any two such normalized valuations agree. -/
theorem rational_zero_unique (v w : Valuation R ℤᵐ⁰) (onto : Function.Surjective v)
    (onto' : Function.Surjective w) (low : v var<1) (low' : w var<1) :
    v=w ∧ v var=exp (-1:ℤ) := by
  have order (u : Valuation R ℤᵐ⁰) (surj : Function.Surjective u) (small : u var<1) : log (u var)= -1 := by
    have sign : log (u var)<0 := by simpa using (log_lt_log (u.ne_zero_iff.mpr RatFunc.X_ne_zero) one_ne_zero).mpr small
    have h := determine_order u surj _ (trailing u small)
    omega
  refine ⟨rational_order_ext v w _ (trailing v low) (trailing w low') ((order v onto low).trans (order w onto' low').symm),?_⟩
  rw [←exp_log (v.ne_zero_iff.mpr RatFunc.X_ne_zero),order v onto low]

end
end ConvexHoles.Tower
