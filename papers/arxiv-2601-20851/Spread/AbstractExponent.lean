import Spread.WeakNikodym
import Spread.CartesianGrid
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite

/-! The abstract's exponent in dimension three, tested on the complement of a plane. -/

namespace Spread
open Finset
open scoped Classical
noncomputable section
variable (F : Type*) [Field F] [Fintype F]

def offPlane : Finset (Fin 3 → F) := univ.filter fun x ↦ x 0 ≠ 0

private theorem missing_zero (p : ↥(offPlane F)ᶜ) : p.val 0 = 0 := by
  simpa [offPlane] using p.property

private def missingEquiv : ↥(offPlane F)ᶜ ≃ (Fin 2 → F) where
  toFun p := Fin.tail p.val
  invFun y := ⟨Fin.cons 0 y,by simp [offPlane]⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases (by simp [missing_zero F p]) (fun j ↦ by simp [Fin.tail]) i
  right_inv _ := by funext i; simp [Fin.tail]

theorem offPlane_deficit : (offPlane F)ᶜ.card = (Fintype.card F)^2 := by
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using Fintype.card_congr (missingEquiv F)

private def axisLine (x : Fin 3 → F) (j : Fin 3) : Line F 3 :=
  ⟨x,Pi.single j 1,by intro h; simpa using congrFun h j⟩

def verticalWitness (p : ↥(offPlane F)ᶜ) : Line F 3 := axisLine F p.val 0

private theorem at_origin (x : Fin 3 → F) (j : Fin 3) : x ∈ linePoints (axisLine F x j) := by
  apply (mem_linePoints ..).mpr
  exact ⟨0,by funext k; simp [Line.atParam,axisLine]⟩

theorem vertical_associated : Associated (offPlane F) (verticalWitness F) := by
  intro p
  refine ⟨at_origin F p.val 0,?_⟩
  intro y hy
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hy
  obtain ⟨t,rfl⟩ := (mem_linePoints ..).mp mem
  have ht : t≠0 := by rintro rfl; apply ne; funext j; simp [Line.atParam,verticalWitness,axisLine]
  simpa [offPlane,verticalWitness,axisLine,Line.atParam,missing_zero F p] using ht

theorem offPlane_nikodym : IsNikodym (offPlane F) := by
  intro x
  by_cases h : x ∈ offPlane F
  · refine ⟨axisLine F x 1,at_origin F x 1,?_⟩
    intro y hy
    obtain ⟨t,rfl⟩ := (mem_linePoints ..).mp (Finset.mem_of_mem_erase hy)
    simpa [offPlane,axisLine,Line.atParam,Pi.single_apply] using h
  · let p : ↥(offPlane F)ᶜ := ⟨x,Finset.mem_compl.mpr h⟩
    exact ⟨verticalWitness F p,vertical_associated F p⟩

private def zeroPlane : Plane F 2 := ⟨Pi.single 0 1,0,0,by simp⟩

theorem vertical_spread : LinesSpread (verticalWitness F) := by
  have hit (p : ↥(offPlane F)ᶜ) : (zeroPlane F).sectionPoint (verticalWitness F p) = missingEquiv F p := by
    funext j
    simp [zeroPlane,Plane.sectionPoint,Plane.chart,Line.atParam,verticalWitness,axisLine,
      missingEquiv,Fin.tail]
  refine ⟨zeroPlane F,?_,?_,?_⟩
  · intro p
    simp [zeroPlane,Plane.transverse,pairing,verticalWitness,axisLine,Pi.single_apply]
  · simpa only [hit] using (missingEquiv F).injective
  · simp only [hit]
    intro ε hε
    refine ⟨0,fun n hn f small orders ↦ ?_⟩
    apply cartesian_zero (fun _ : Fin 2 ↦ (univ : Finset F)) (fun _ ↦ card_univ) f
    · intro y hy
      obtain ⟨p,rfl⟩ := (missingEquiv F).surjective y
      exact orders p
    · have card : Fintype.card ↥(offPlane F)ᶜ = (Fintype.card F)^2 := by
        rw [Fintype.card_coe,offPlane_deficit]
      rw [card,Nat.cast_pow] at small
      have root : (((Fintype.card F:ℝ)^2)^(1/(2:ℝ))) = Fintype.card F := by
        simpa [one_div] using Real.pow_rpow_inv_natCast (Nat.cast_nonneg (Fintype.card F) (α:=ℝ)) (by decide : (2:ℕ)≠0)
      norm_num only [Nat.cast_ofNat] at small
      rw [root] at small
      have pos : 0≤ε*((Fintype.card F:ℝ)*n) := by positivity
      have lim : (f.totalDegree:ℝ)<n*(Fintype.card F:ℝ) := by nlinarith
      exact_mod_cast lim

/-- Consequence in dimension three of the uniform deficit exponent in the abstract. -/
def printedAbstract : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ (K : Type) [Field K] [Fintype K] (N : Finset (Fin 3 → K))
    (L : ↥Nᶜ → Line K 3), IsNikodym N → Associated N L → LinesSpread (r := 2) L →
    (Nᶜ.card:ℝ) ≤ C*(Fintype.card K:ℝ)^(3/(2:ℝ))

theorem refute_printedAbstract : ¬ printedAbstract := by
  rintro ⟨C,hC,h⟩
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (⌈(C+1)^2⌉₊+1)
  letI : Fact p.Prime := ⟨prime⟩
  have bd := h (ZMod p) (offPlane (ZMod p)) (verticalWitness (ZMod p))
    (offPlane_nikodym _) (vertical_associated _) (vertical_spread _)
  rw [offPlane_deficit,ZMod.card,Nat.cast_pow] at bd
  have pp : 0<(p:ℝ) := by exact_mod_cast prime.pos
  have big : (C+1)^2<(p:ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈(C+1)^2⌉₊<p))
  have root := Real.sq_sqrt pp.le
  have lt : C<Real.sqrt p := by nlinarith [Real.sqrt_nonneg (p:ℝ)]
  have pow : (p:ℝ)^(3/(2:ℝ))=(p:ℝ)*Real.sqrt p := by
    rw [show 3/(2:ℝ)=1+1/2 by norm_num,Real.rpow_add pp,Real.rpow_one,Real.sqrt_eq_rpow]
  rw [pow] at bd
  have step := mul_lt_mul_of_pos_right lt (Real.sqrt_pos.mpr pp)
  have step' := mul_lt_mul_of_pos_right step pp
  have e := congrArg (fun x : ℝ ↦ x*p) root
  dsimp at e
  nlinarith only [bd,step',e]

end
end Spread
