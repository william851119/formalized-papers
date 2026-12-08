import EvenDegeneracy.PairedSides
import Mathlib.Logic.Equiv.Fin.Basic

namespace VertexMinor.Bipartite.Align
open Finset CliquePowers.Entropy EvenDegeneracy.Random
open scoped Classical
noncomputable section

/-- The finite fair law; on adjacency arrays this is independent Bernoulli(1/2). -/
def flatLaw (X : Type*) [Fintype X] [Nonempty X] : Law X where
  mass _ := (Fintype.card X:ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

theorem flat_equiv {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (e : X ≃ Y) :
    push (flatLaw X) e=flatLaw Y := by
  apply Law.ext_mass
  intro y
  rw [push_mass]
  simp [flatLaw,Equiv.apply_eq_iff_eq_symm_apply,Fintype.card_congr e]

theorem flat_iid (X : Type*) [Fintype X] [DecidableEq X] :
    flatLaw (X→Bit)=iidBits (1/2) (by norm_num) (by norm_num) X := by
  apply Law.ext_mass
  intro x
  change (Fintype.card (X→Bit):ℝ)⁻¹=∏ i,bitMass (1/2) (x i)
  have atom (b : Bit) : bitMass (1/2) b=1/2 := by rcases bit_cases b with rfl|rfl <;> norm_num [bitMass]
  simp_rw [atom]
  simp [Bit,ZMod.card,one_div]

theorem flat_prob_equiv {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (e : X ≃ Y) (E : Y→Prop) : prob (flatLaw X) (fun x=>E (e x))=prob (flatLaw Y) E := by
  rw [←prob_after_push,flat_equiv]

theorem flat_prod (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    flatLaw (X×Y)=independentPair (flatLaw X) (flatLaw Y) := by
  apply Law.ext_mass
  intro xy
  simp [flatLaw,independentPair,Fintype.card_prod,mul_comm]

theorem flat_ignores {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (E : Y→Prop) :
    prob (flatLaw (X×Y)) (fun xy=>E xy.2)=prob (flatLaw Y) E := by
  rw [flat_prod,←prob_after_push _ Prod.snd,independentPair_snd]

theorem flat_coin {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (e : X ≃ Bit×Y×Z) (b : Bit) (E : Z→Prop) :
    prob (flatLaw X) (fun x=>(e x).1=b ∧ E (e x).2.2)=(1/2)*prob (flatLaw Z) E := by
  rw [←prob_after_push (flatLaw X) e (fun z=>z.1=b ∧ E z.2.2),flat_equiv,flat_prod]
  rw [prob_rectangle (flatLaw Bit) (flatLaw (Y×Z)) (fun z=>z=b) (fun z=>E z.2),flat_ignores]
  simp [prob,flatLaw,Bit,ZMod.card,one_div]

theorem prob_split {X : Type*} [Fintype X] (P : Law X) (test : X→Bit) (E : X→Prop) :
    prob P E=prob P (fun x=>test x=1 ∧ E x)+prob P (fun x=>test x=0 ∧ E x) := by
  rw [prob,prob,prob,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases bit_cases (test x) with h|h <;> by_cases yes : E x <;> simp [h,yes]

end
end VertexMinor.Bipartite.Align
