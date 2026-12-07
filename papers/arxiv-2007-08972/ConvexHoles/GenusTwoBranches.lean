import ConvexHoles.ArtinSchreier
import ConvexHoles.TrigonalBasis
import ConvexHoles.EllipticCurve
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing

namespace ConvexHoles
open PowerSeries Finset
open scoped Classical
noncomputable section

private instance : CharP FormalBits 2 :=
  charP_of_injective_ringHom (PowerSeries.C_injective (R:=BitField)) 2

private theorem add_self_f {A : Type*} [CommRing A] [CharP A 2] (x : A) : x+x=0 := by
  rw [←two_mul,show (2:A)=0 from CharP.cast_eq_zero A 2,zero_mul]

/-- Finite branches on the two sheets above x=0,1. The additive
equation U²+(x³+x+1)U=x²+x is nonsingular in U at each such point. -/
private def denominator (x : FormalBits) := x^3+x+1
private def finiteU (i : Fin 4) :=
  let x := ellipticX i
  let d := denominator x
  d*(artinSchreierRoot ((x^2+x)*(d⁻¹)^2)+PowerSeries.C (ellipticPoints i).2)

private theorem d_unit (i : Fin 4) : constantCoeff (denominator (ellipticX i))=1 := by
  have eq (b : BitField) : b^3+b+1=1 := by fin_cases b <;> decide
  simp [denominator,eq]

@[simp] private theorem finiteU_zero (i : Fin 4) : constantCoeff (finiteU i)=(ellipticPoints i).2 := by
  simp [finiteU,d_unit]

private theorem finite_equation (i : Fin 4) :
    (finiteU i)^2 + denominator (ellipticX i)*finiteU i=(ellipticX i)^2+ellipticX i := by
  let x := ellipticX i
  let d := denominator x
  let h := (x^2+x)*(d⁻¹)^2
  let b := (ellipticPoints i).2
  have binary (c : BitField) : c^2+c=0 := by fin_cases c <;> decide
  have az : constantCoeff h=0 := by simp [h,x,binary]
  have eq : (artinSchreierRoot h+PowerSeries.C b)^2+(artinSchreierRoot h+PowerSeries.C b)=h := by
    rw [add_pow_char,←map_pow,add_add_add_comm,artinSchreierRoot_equation h az,←map_add,binary,map_zero,add_zero]
  have inv : d*d⁻¹=1 := PowerSeries.mul_inv_cancel _ (by rw [d_unit i]; exact one_ne_zero)
  change (d*(artinSchreierRoot h+PowerSeries.C b))^2+d*(d*(artinSchreierRoot h+PowerSeries.C b))=x^2+x
  calc
    _ = d^2*((artinSchreierRoot h+PowerSeries.C b)^2+(artinSchreierRoot h+PowerSeries.C b)) := by ring
    _ = (x^2+x)*(d*d⁻¹)^2 := by rw [eq]; dsimp [h]; ring
    _ = _ := by rw [inv]; simp

/-- In the reciprocal chart T=1/x the regular solution satisfies
T³U²+(1+T²+T³)U=T+T². Its coefficients are determined successively. -/
private def infinityCoeff (n : ℕ) : BitField :=
  (if n=1 then 1 else 0)+(if n=2 then 1 else 0)
    - (if 2≤n then infinityCoeff (n-2) else 0)
    - (if 3≤n then infinityCoeff (n-3) else 0)
    - (if 3≤n ∧ 2∣(n-3) then infinityCoeff ((n-3)/2) else 0)
termination_by n
decreasing_by all_goals omega

private def infU : FormalBits := PowerSeries.mk infinityCoeff
private def shift (g : FormalBits) : FormalBits := PowerSeries.mk (fun j => g.coeff (j+1))
private def infV : FormalBits := shift infU + 1
private def infW : FormalBits := shift infV + 1
local notation "T" => (PowerSeries.X : FormalBits)

private theorem inf_coef (j : ℕ) : infU.coeff j=infinityCoeff j := coeff_mk ..
private theorem small_coeffs : infinityCoeff 0=0 ∧ infinityCoeff 1=1 ∧ infinityCoeff 2=1 := by
  have z : infinityCoeff 0=0 := by rw [infinityCoeff]; norm_num
  have a : infinityCoeff 1=1 := by rw [infinityCoeff]; norm_num
  have b : infinityCoeff 2=1 := by rw [infinityCoeff]; norm_num [z]
  exact ⟨z,a,b⟩

private theorem infZeros : constantCoeff infU=0 ∧ constantCoeff infV=0 ∧ constantCoeff infW=0 := by
  obtain ⟨z,a,b⟩ := small_coeffs
  simp [infV,infW,shift,←coeff_zero_eq_constantCoeff,inf_coef,z,a,b,add_self_f]

private theorem mul_shift (g : FormalBits) (hz : constantCoeff g=0) : T*shift g=g := by
  simpa [shift,hz] using (eq_X_mul_shift_add_const g).symm

private theorem infCharts : T*infV=infU+T ∧ T*infW=infV+T := by
  exact ⟨by rw [infV,mul_add,mul_shift infU infZeros.1,mul_one],
    by rw [infW,mul_add,mul_shift infV infZeros.2.1,mul_one]⟩

private theorem inf_equation :
    T^3*infU^2+(1+T^2+T^3)*infU=T+T^2 := by
  have recur : infU=T+T^2-T^2*infU-T^3*infU-T^3*infU^2 := by
    ext n
    conv_lhs => rw [inf_coef,infinityCoeff]
    simp only [map_sub,map_add,coeff_X,coeff_X_pow,coeff_X_pow_mul',formal_square infU,
      PowerSeries.coeff_expand,inf_coef]
    by_cases h : 3≤n <;> simp [h]
  linear_combination recur

/-- The regular coordinates at the four finite points and at the regular
branch over infinity. The sixth point is reserved for the pole. -/
def genusU : Fin 5 → FormalBits := Fin.cons infU finiteU
def genusV : Fin 5 → FormalBits := Fin.cons infV (fun i => ellipticX i*finiteU i+1)
def genusW : Fin 5 → FormalBits := Fin.cons infW (fun i => ellipticX i*(ellipticX i*finiteU i+1)+1)

/-- The three leading-weight relations of the affine genus-two model. -/
private theorem affine_relations {A : Type*} [CommRing A] [CharP A 2] (x u : A)
    (eq : u^2+(x^3+x+1)*u=x^2+x) : TrigonalRelations u (x*u+1) (x*(x*u+1)+1) := by
  have two : (2:A)=0 := CharP.cast_eq_zero A 2
  refine ⟨?_,?_,?_⟩
  · linear_combination -u*two
  · linear_combination -u*eq + (x^3*u^2-u)*two
  · linear_combination (-x*u-1)*eq + (x^4*u^2+x^3*u-u)*two

private theorem inverse_relations {K : Type*} [Field K] [CharP K 2] (r u v w : K)
    (nz : r≠0) (eq : r^3*u^2+(1+r^2+r^3)*u=r+r^2) (vEq : r*v=u+r) (wEq : r*w=v+r) :
    TrigonalRelations u v w := by
  have v' : v=r⁻¹*u+1 := by field_simp; linear_combination vEq
  have w' : w=r⁻¹*v+1 := by field_simp; linear_combination wEq
  rw [w',v']
  apply affine_relations
  field_simp
  linear_combination eq

theorem genus_relations (i : Fin 5) : TrigonalRelations (genusU i) (genusV i) (genusW i) := by
  refine Fin.cases ?_ (fun j => affine_relations _ _ (finite_equation j)) i
  let F := FractionRing FormalBits
  let map := algebraMap FormalBits F
  have inj : Function.Injective map := IsFractionRing.injective _ _
  letI : CharP F 2 := charP_of_injective_ringHom inj 2
  have h0 := inverse_relations (map T) (map infU) (map infV) (map infW)
    (by exact (map_ne_zero_iff _ inj).mpr PowerSeries.X_ne_zero)
    (by simpa only [map_add,map_mul,map_pow,map_one] using congrArg map inf_equation)
    (by simpa only [map_mul,map_add] using congrArg map infCharts.1)
    (by simpa only [map_mul,map_add] using congrArg map infCharts.2)
  change TrigonalRelations infU infV infW
  rcases h0 with ⟨h1,h2,h3⟩
  refine ⟨inj ?_,inj ?_,inj ?_⟩
  all_goals simp only [map_add,map_sub,map_pow,map_mul]; assumption

/-- Constant terms distinguish the five regular evaluation points. -/
theorem genus_labels_injective : Function.Injective (fun i : Fin 5 =>
    (constantCoeff (genusU i),constantCoeff (genusV i),constantCoeff (genusW i))) := by
  let enc (p : BitField × BitField) := (p.2,p.1*p.2+1,p.1*(p.1*p.2+1)+1)
  have nz (p : BitField × BitField) : enc p≠(0,0,0) := by
    intro h
    have b : p.2=0 := congrArg Prod.fst h
    have v : p.1*p.2+1=0 := congrArg (fun q => q.2.1) h
    simp [b] at v
  have inject : Function.Injective enc := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain rfl : b=d := congrArg Prod.fst h
    have e : a*b+1=c*b+1 := congrArg (fun q => q.2.1) h
    have e' : a*(a*b+1)+1=c*(c*b+1)+1 := congrArg (fun q => q.2.2) h
    congr 1
    by_cases bz : b=0
    · simpa [bz] using e'
    · exact (mul_right_cancel₀ bz) (add_right_cancel e)
  have at0 : (constantCoeff (genusU 0),constantCoeff (genusV 0),constantCoeff (genusW 0)) =
      (0,0,0) := by simp [genusU,genusV,genusW,infZeros]
  have atFin (j : Fin 4) : (constantCoeff (genusU j.succ),constantCoeff (genusV j.succ),constantCoeff (genusW j.succ)) =
      enc (ellipticPoints j) := by simp [genusU,genusV,genusW,enc]
  intro i j
  refine Fin.cases ?_ (fun l => ?_) i <;> refine Fin.cases ?_ (fun r => ?_) j
  · intro; rfl
  · intro eq; exact False.elim (nz _ ((atFin r).symm.trans (eq.symm.trans at0)))
  · intro eq; exact False.elim (nz _ ((atFin l).symm.trans (eq.trans at0)))
  · intro eq; exact congrArg Fin.succ (ellipticPoints.injective (inject ((atFin l).symm.trans (eq.trans (atFin r)))))

theorem genus_local_parameter (k : Fin 5 → ℕ) (S : Subalgebra BitField (JetProduct k))
    (U : (fun i => jet (k i) (genusU i))∈S) (V : (fun i => jet (k i) (genusV i))∈S)
    (W : (fun i => jet (k i) (genusW i))∈S) (i : Fin 5) :
    ∃ u∈S, u i=jet (k i) T := by
  let u : JetProduct k := fun i => jet (k i) (genusU i)
  let v : JetProduct k := fun i => jet (k i) (genusV i)
  let w : JetProduct k := fun i => jet (k i) (genusW i)
  refine Fin.cases ?_ (fun j => ?_) i
  · apply jet_local_parameter k S 0 u (v+1) U (S.add_mem V S.one_mem) (infV+1)
    · have hx : infU=T*(infV+1) := by
        rw [mul_add,infCharts.1,mul_one,add_assoc,add_self_f,add_zero]
      change jet (k 0) infU=_
      rw [hx,map_mul]; simp [v,genusV]
    · simp [v,genusV]
    · simp [infZeros]
  · let a := (ellipticPoints j).1
    let b := (ellipticPoints j).2
    have choose (A B : JetProduct k) (am : A∈S) (bm : B∈S) (g : FormalBits)
        (one : constantCoeff g=1) (gval : B j.succ=jet _ g)
        (aval : A j.succ=jet _ (ellipticX j*g+1)) :
        ∃ u∈S, u j.succ=jet (k j.succ) T := by
      apply jet_local_parameter k S j.succ ((A-1)-algebraMap BitField _ a*B) B
        (S.sub_mem (S.sub_mem am S.one_mem) (S.mul_mem (S.algebraMap_mem _) bm)) bm g _ gval one
      change (A j.succ-1)-algebraMap BitField _ a*B j.succ = _
      rw [aval,gval]
      change _ - jet _ (PowerSeries.C a)*jet _ g = _
      rw [←map_mul,←map_one (jet (k j.succ)),←map_sub,←map_sub,←map_mul]
      congr 1
      simp [ellipticX,a,add_mul]
    by_cases bz : b=0
    · apply choose w v W V (ellipticX j*finiteU j+1)
      · simp [show (ellipticPoints j).2=0 from bz]
      · rfl
      · rfl
    · have bits (c : BitField) : c=0 ∨ c=1 := by fin_cases c <;> first | left; rfl | right; rfl
      have one : b=1 := (bits b).resolve_left bz
      apply choose v u V U (finiteU j)
      · simpa using one
      · rfl
      · rfl

end
end ConvexHoles
