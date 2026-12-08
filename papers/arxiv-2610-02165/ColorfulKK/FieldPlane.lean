import ColorfulKK.AffineDirections
import Mathlib.FieldTheory.Finite.GaloisField

namespace ColorfulKK.FieldPlane
open Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- None denotes the vertical slope. -/
def slope (x y : K×K) : Option K :=
  if x.1=y.1 then none else some ((y.2-x.2)/(y.1-x.1))

def height : Option K→(K×K)→K
  | none,x => x.1
  | some m,x => x.2-m*x.1

theorem slope_symm (x y : K×K) : slope x y=slope y x := by
  by_cases same : x.1=y.1
  · simp [slope,same]
  · simp only [slope,if_neg same,if_neg (Ne.symm same),Option.some.injEq]
    rw [←neg_sub x.2 y.2,←neg_sub x.1 y.1,neg_div_neg_eq]

theorem slope_iff {x y : K×K} (ne : x≠y) (c : Option K) : slope x y=c ↔ height c x=height c y := by
  cases c with
  | none => by_cases h : x.1=y.1 <;> simp [slope,height,h]
  | some m =>
    by_cases h : x.1=y.1
    · have unequal : x.2≠y.2 := fun eq=>ne (Prod.ext h eq)
      simp [slope,height,h,unequal]
    · have den : y.1-x.1≠0 := sub_ne_zero.mpr (Ne.symm h)
      simp only [slope,if_neg h,Option.some.injEq,height,div_eq_iff den]
      constructor <;> intro e <;> linear_combination -e

variable (K) [Fintype K]
def colorEquiv : Option K≃Fin (Fintype.card K+1) :=
  (Fintype.equivFin (Option K)).trans (finCongr Fintype.card_option)

def graph : Graph (K×K) (Fintype.card K+1) where
  color x y := if x=y then none else some (colorEquiv K (slope x y))
  loopless _ := if_pos rfl
  symm x y := by by_cases eq : x=y <;> simp [eq,Ne.symm,slope_symm x y]

theorem color_of_ne {x y : K×K} (ne : x≠y) :
    (graph K).color x y=some (colorEquiv K (slope x y)) := if_neg ne

theorem mem_line {x y : K×K} (c : Option K) :
    y∈(graph K).line x (colorEquiv K c) ↔ height c x=height c y := by
  rw [(graph K).mem_line]
  by_cases eq : x=y
  · simp [eq]
  · simp only [Ne.symm eq,false_or,color_of_ne K eq,Option.some.injEq,Equiv.apply_eq_iff_eq,slope_iff eq]

private def lineParam (x : K×K) (c : Option K) : K≃↥((graph K).line x (colorEquiv K c)) := by
  cases c with
  | none =>
    exact ⟨fun t=>⟨(x.1,t),(mem_line K none).mpr rfl⟩,fun y=>y.val.2,fun _=>rfl,
      fun y=>Subtype.ext (Prod.ext (show x.1=y.val.1 from (mem_line K none (x:=x)).mp y.prop) rfl)⟩
  | some m =>
    refine ⟨fun t=>⟨(t,height (some m) x+m*t),(mem_line K (some m)).mpr (by simp [height])⟩,
      fun y=>y.val.1,fun _=>rfl,?_⟩
    intro y
    apply Subtype.ext
    change (y.val.1,height (some m) x+m*y.val.1)=y.val
    refine Prod.ext ?_ ?_
    · rfl
    have eq := (mem_line K (some m)).mp y.prop
    change height (some m) x+m*y.val.1=y.val.2
    change height (some m) x=y.val.2-m*y.val.1 at eq
    rw [eq]; ring

theorem lineModel : (graph K).LineModel := by
  have two : 2≤Fintype.card K := Fintype.one_lt_card
  refine ⟨by omega,by simp [Fintype.card_prod,pow_two],fun _ _ ne=>by simp [color_of_ne K ne],?_,?_⟩
  · intro x c
    obtain ⟨d,rfl⟩ := (colorEquiv K).surjective c
    simpa only [Fintype.card_coe,Nat.add_sub_cancel] using (Fintype.card_congr (lineParam K x d)).symm
  · intro x c y hy
    obtain ⟨d,rfl⟩ := (colorEquiv K).surjective c
    have atY := (mem_line K d).mp hy
    ext z
    rw [mem_line,mem_line,atY]

theorem planeColoring : (graph K).PlaneColoring := (graph K).lemma6_4 (lineModel K).planeCounts

end
end ColorfulKK.FieldPlane
