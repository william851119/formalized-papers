import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finite.Basic

namespace Oddtown.Projective
open Finset Matrix Module Projectivization
open scoped Classical
noncomputable section

abbrev Point (K : Type*) [Field K] (s : ℕ) := Projectivization K (Fin s → K)

noncomputable instance instFintypePoint (K : Type*) [Field K] [Fintype K] (s : ℕ) :
    Fintype (Point K s) := Fintype.ofFinite _

variable {K : Type*} [Field K] [Fintype K] {s : ℕ}

def support (x : Point K s) : Finset (Point K s) :=
  univ.filter fun y => x.rep ⬝ᵥ y.rep ≠ 0

def matrix (R K : Type*) [Zero R] [One R] [Field K] [Fintype K] (s : ℕ) :
    Matrix (Point K s) (Point K s) R :=
  fun x y => if y ∈ support x then 1 else 0

theorem mem_support (x y : Point K s) : y∈support x ↔ x.rep ⬝ᵥ y.rep ≠ 0 := by simp [support]

theorem card_points (K : Type*) [Field K] [Fintype K] (s : ℕ) :
    Fintype.card (Point K s) = (Fintype.card K ^ s-1)/(Fintype.card K-1) := by
  simpa [Point,Nat.card_eq_fintype_card] using Projectivization.card'' K (Fin s→K)

/-- Normalize the representative by setting its first nonvanishing linear
measurement to one. Any further scale-invariant condition is preserved. -/
private def chart (f : (Fin s→K) →ₗ[K] K) (P : (Fin s→K) → Prop)
    (stable : ∀ (a : K), a≠0 → ∀ v, P (a • v) ↔ P v) :
    {y : Point K s // f y.rep ≠ 0 ∧ P y.rep} ≃
    {v : Fin s→K // f v = 1 ∧ P v} where
  toFun y := ⟨(f y.1.rep)⁻¹ • y.1.rep,by simp [y.2.1],
    (stable _ (inv_ne_zero y.2.1) _).mpr y.2.2⟩
  invFun v := by
    have ne : v.1 ≠ 0 := fun eq => one_ne_zero (by rw [←v.2.1,eq,map_zero])
    refine ⟨mk K v.1 ne,?_⟩
    obtain ⟨a,eq⟩ := exists_smul_eq_mk_rep K v.1 ne
    rw [←eq,Units.smul_def,map_smul,v.2.1,smul_eq_mul,mul_one]
    exact ⟨a.ne_zero,(stable a a.ne_zero _).mpr v.2.2⟩
  left_inv y := by
    apply Subtype.ext
    change mk K _ _ = y.1
    conv_rhs => rw [←mk_rep y.1]
    exact (mk_eq_mk_iff' K ..).mpr ⟨_,rfl⟩
  right_inv v := by
    apply Subtype.ext
    change (f (mk K v.1 _).rep)⁻¹ • (mk K v.1 _).rep = v.1
    obtain ⟨a,eq⟩ := exists_smul_eq_mk_rep K v.1 (by
      intro h; have hv := v.2.1; rw [h,map_zero] at hv; exact zero_ne_one hv)
    rw [←eq,Units.smul_def,map_smul,v.2.1,smul_eq_mul,mul_one,smul_smul,inv_mul_cancel₀ a.ne_zero,one_smul]

private def measurements {k : ℕ} (rows : Fin k → Fin s → K) :
    (Fin s→K) →ₗ[K] (Fin k→K) := LinearMap.pi (fun i => dotProductEquiv K _ (rows i))

omit [Fintype K] in
private theorem measurements_surjective {k : ℕ} {rows : Fin k→Fin s→K}
    (ind : LinearIndependent K rows) : Function.Surjective (measurements rows) := by
  rw [←LinearMap.range_eq_top]
  apply top_unique
  rw [←span_flip_eq_top_iff_linearIndependent.mpr ind]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨Pi.single j 1,funext fun i => dotProduct_single_one (rows i) j⟩

private theorem fiber_card {T : Type*} [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    (f : (Fin s→K) →ₗ[K] T) (sur : Function.Surjective f) (t : T) :
    Nat.card {v : Fin s → K // f v=t} = Fintype.card K ^ (s-finrank K T) := by
  let E : {v : Fin s→K // f v=t} ≃ LinearMap.ker f :=
    AddMonoidHom.fiberEquivKerOfSurjective (f:=f.toAddMonoidHom) sur t
  letI : Fintype (LinearMap.ker f) := Fintype.ofFinite _
  have dim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi] at dim
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=K)]
  congr 1
  simpa using (show finrank K (LinearMap.ker f)=Fintype.card (Fin s)-finrank K T by omega)

/-- Lemma 2.3, the weight of one row of the complement incidence matrix. -/
theorem card_support (x : Point K s) : (support x).card=Fintype.card K^(s-1) := by
  let f := dotProductEquiv K (Fin s) x.rep
  have sur : Function.Surjective f := LinearMap.range_eq_top.mp
    (Module.Dual.range_eq_top_of_ne_zero (by simpa [f] using x.rep_nonzero))
  let e : (support x) ≃ {v : Fin s→K // f v=1} :=
    (Equiv.subtypeEquivRight (fun y => by simp [mem_support,f])).trans
      ((chart f (fun _ => True) (by simp)).trans (Equiv.subtypeEquivRight (by simp)))
  simpa using (Nat.card_congr e).trans (fiber_card f sur 1)

private def split_second (f g : (Fin s→K) →ₗ[K] K) :
    {v : Fin s→K // f v=1 ∧ g v≠0} ≃
    Σ a : Kˣ, {v : Fin s→K // ![f v,g v]=![1,(a:K)]} := by
  let gather (v : Σ a : Kˣ, {v : Fin s→K // ![f v,g v]=![1,(a:K)]}) :
      {v : Fin s→K // f v=1 ∧ g v≠0} := ⟨v.2.1,by simpa using congrFun v.2.2 (0 : Fin 2),by
    have eq : g v.2.1=(v.1:K) := congrFun v.2.2 (1 : Fin 2)
    exact eq.trans_ne v.1.ne_zero⟩
  refine (Equiv.ofBijective gather ⟨?_,?_⟩).symm
  · rintro ⟨a,v,hv⟩ ⟨b,w,hw⟩ eq
    have vw : v=w := congrArg Subtype.val eq
    subst w
    have ab : a=b := Units.ext (congrFun (hv.symm.trans hw) (1 : Fin 2))
    subst b
    rfl
  · rintro ⟨v,hv,pv⟩
    exact ⟨⟨Units.mk0 _ pv,v,by simp [hv]⟩,rfl⟩

/-- Lemma 2.3, the number of columns occurring in two different rows. -/
theorem card_inter_support {x y : Point K s} (diff : x≠y) :
    (support x ∩ support y).card = (Fintype.card K-1)*Fintype.card K^(s-2) := by
  let f := dotProductEquiv K (Fin s) x.rep
  let g := dotProductEquiv K (Fin s) y.rep
  let L := measurements ![x.rep,y.rep]
  have sur := measurements_surjective (Projectivization.linearIndependent_pair_iff_ne.mpr diff)
  let e : (support x ∩ support y : Finset _) ≃
      (Σ a : Kˣ, {v : Fin s→K // ![f v,g v]=![1,(a:K)]}) :=
    (Equiv.subtypeEquivRight (fun z => by simp [mem_support,f,g])).trans
      ((chart f (fun v => g v≠0) (by intros; simp_all)).trans (split_second f g))
  have fib (a : Kˣ) : Nat.card {v : Fin s→K // ![f v,g v]=![1,(a:K)]} =
      Fintype.card K^(s-2) := by
    have eq (v : Fin s→K) : L v=![f v,g v] := by
      funext i; fin_cases i <;> rfl
    simpa [eq,L] using fiber_card L sur ![1,(a:K)]
  have cnt := Nat.card_congr e
  rw [Nat.card_sigma] at cnt
  simp_rw [fib] at cnt
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,sum_const,card_univ,
    Fintype.card_units,nsmul_eq_mul,Nat.cast_id] using cnt

end
end Oddtown.Projective
