import AlmostNets.Digits
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring

namespace AlmostNets
noncomputable section
open scoped Classical
open Finset
variable {q d : ℕ} [NeZero q]

def weight (J : Finset (Fin d)) (a : Fin d → ZMod q) : ZMod q := ∑ j ∈ J, a j

def extendDigits (I : Finset (Fin d)) (a : I → ZMod q) (j : Fin d) : ZMod q :=
  if hj : j ∈ I then a ⟨j,hj⟩ else 0

def differenceChar (I J K : Finset (Fin d)) : AddChar (I → ZMod q) ℂ where
  toFun a := ZMod.stdAddChar (weight J (extendDigits I a) - weight K (extendDigits I a))
  map_zero_eq_one' := by simp [weight,extendDigits]
  map_add_eq_mul' a b := by
    have add (j : Fin d) : extendDigits I (a+b) j = extendDigits I a j + extendDigits I b j := by
      by_cases hj : j∈I <;> simp [hj,extendDigits]
    simp only [weight,add,Finset.sum_add_distrib]
    rw [show (∑ j ∈ J, extendDigits I a j) + _ - ((∑ j ∈ K, extendDigits I a j) + _) =
      (weight J (extendDigits I a)-weight K (extendDigits I a)) +
      (weight J (extendDigits I b)-weight K (extendDigits I b)) by unfold weight; abel,
      AddChar.map_add_eq_mul]
    rfl

theorem differenceChar_sum (hq : 2≤q) (I J K : Finset (Fin d)) (j : Fin d)
    (hi : j∈I) (hj : j∈J) (hk : j∉K) : ∑ a, differenceChar (q:=q) I J K a = 0 := by
  apply AddChar.sum_eq_zero_of_ne_one
  intro he
  let a : I → ZMod q := fun i ↦ if (i : Fin d)=j then 1 else 0
  have ev (l : Fin d) : extendDigits I a l = (if l=j then 1 else 0) := by
    by_cases hl : l=j
    · subst l; simp [extendDigits,a,hi]
    · by_cases h : l∈I <;> simp [a,extendDigits,h,hl]
  have e := DFunLike.congr_fun he a
  change ZMod.stdAddChar (weight J (extendDigits I a) - weight K (extendDigits I a)) = 1 at e
  simp [weight,ev,hj,hk] at e
  have zero : (1 : ZMod q)=0 := ZMod.injective_stdAddChar (e.trans ZMod.stdAddChar.map_zero_eq_one.symm)
  haveI : Fact (1<q) := ⟨by omega⟩
  exact one_ne_zero zero

theorem sum_over_digits {X Y : Type*} [Fintype Y] [DecidableEq Y] (S : Finset X)
    (tag : X → Y) (f : Y → ℂ) :
    ∑ x ∈ S, f (tag x) = ∑ a, ((S.filter (fun x ↦ tag x=a)).card : ℂ)*f a := by
  classical
  have s (a : Y) : ((S.filter (fun x ↦ tag x=a)).card : ℂ)*f a =
      ∑ x ∈ S, if tag x=a then f a else 0 := by rw [← Finset.sum_filter]; simp
  simp_rw [s]
  rw [Finset.sum_comm]
  simp

private theorem norm_stdAddChar (a : ZMod q) : ‖ZMod.stdAddChar a‖=1 := by
  simp [ZMod.stdAddChar_apply]

/-- Character estimate before normalization, for the actual digit rows. -/
theorem digit_correlation {n : ℕ} {m ε : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m ε P) (hq : 2≤q) (B : BasicBox q d)
    (I J K : Finset (Fin d)) (hJ : J⊆I) (hK : K⊆I)
    (level : B.level+I.card=n) (j : Fin d) (hj : j∈J) (hk : j∉K) :
    ‖∑ x ∈ P.filter (·∈ B.carrier), ZMod.stdAddChar
      (weight J (fun i ↦ ZMod.finEquiv q (B.digit (by omega) x i)) -
       weight K (fun i ↦ ZMod.finEquiv q (B.digit (by omega) x i)))‖ ≤
       (q : ℝ)^I.card*(ε*m) := by
  classical
  let hpos : 0<q := by omega
  let tag (x : Point d) (i : I) := B.digit hpos x i
  let e : (I → Fin q) ≃ (I → ZMod q) := Equiv.piCongrRight (fun _ ↦ (ZMod.finEquiv q).toEquiv)
  let f (a : I → Fin q) := differenceChar (q:=q) I J K (e a)
  have key (x : Point d) : ZMod.stdAddChar
      (weight J (fun i ↦ ZMod.finEquiv q (B.digit hpos x i)) -
       weight K (fun i ↦ ZMod.finEquiv q (B.digit hpos x i))) = f (tag x) := by
    change ZMod.stdAddChar _ = ZMod.stdAddChar _
    congr 1
    apply congrArg₂ (·-·) <;> apply Finset.sum_congr rfl
    · intro i hi; simp [extendDigits,hJ hi,e,tag]
    · intro i hi; simp [extendDigits,hK hi,e,tag]
  have zer : ∑ a, f a = 0 :=
    (e.sum_comp (differenceChar (q:=q) I J K)).trans (differenceChar_sum hq I J K j (hJ hj) hj hk)
  have cnt (a : I → Fin q) := net.boxes (B.split I a) ((B.split_level I a).trans level)
  let c (a : I → Fin q) : ℝ := (B.split I a).count P
  have bound (a : I → Fin q) : |c a-m| ≤ ε*m := by
    have b := cnt a
    dsimp [c]
    rw [abs_le]
    constructor <;> linarith [b.1,b.2]
  have eq : ∑ a, (c a : ℂ)*f a = ∑ a, ((c a : ℂ)-(m : ℂ))*f a := by
    simp [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,zer]
  simp_rw [key]
  rw [sum_over_digits _ tag f]
  have convertCount (a : I → Fin q) :
      (((P.filter (·∈B.carrier)).filter (fun x ↦ tag x=a)).card : ℂ) = (c a : ℂ) := by
    dsimp only [c,tag]
    rw [← B.count_split I a hpos P net.unitCube,Complex.ofReal_natCast]
  simp_rw [convertCount]
  rw [eq]
  calc
    _ ≤ ∑ a, ‖((c a : ℂ)-(m : ℂ))*f a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : I → Fin q, ε*m := by
      apply Finset.sum_le_sum
      intro a _
      have norm : ‖f a‖=1 := norm_stdAddChar _
      simpa only [norm_mul,norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        using bound a
    _ = _ := by simp [Fintype.card_pi]

end
end AlmostNets
