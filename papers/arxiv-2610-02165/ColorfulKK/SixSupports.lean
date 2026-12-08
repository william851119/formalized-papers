import ColorfulKK.Triangle

namespace ColorfulKK.ThreeColors
open Finset
open scoped Classical
noncomputable section

abbrev Palette := Option (Fin 3)
def next : Fin 3→Fin 3 := ![1,2,0]
def prev : Fin 3→Fin 3 := ![2,0,1]

/-- A vertex replacing position i preserves both incident colors. The three
edges on the old predecessor and the ordered new pair must form a rainbow triangle. -/
def Fits (base a b : Fin 3→Palette) (w : Palette) (i : Fin 3) : Prop :=
  a (next i)=base (prev i) ∧ a (prev i)=base (next i) ∧
    a (prev i)≠b (prev i) ∧ a (prev i)≠w ∧ b (prev i)≠w

theorem color_cases (base : Fin 3→Palette) (valid : ∀i,(base i).isSome=true)
    (inj : Function.Injective base) {w : Palette} (present : w.isSome=true) :
    w=base 0 ∨ w=base 1 ∨ w=base 2 := by
  let f (i : Fin 3) := (base i).get (valid i)
  have spec (i : Fin 3) : some (f i)=base i := Option.some_get (valid i)
  have fi : Function.Injective f := fun i j e=>inj ((spec i).symm.trans ((congrArg some e).trans (spec j)))
  obtain ⟨i,hi⟩ := (Finite.surjective_of_injective fi) (w.get present)
  have eq : w=base i := (Option.some_get present).symm.trans ((congrArg some hi.symm).trans (spec i))
  fin_cases i <;> simp_all

private theorem same_order (base a b : Fin 3→Palette) (w : Palette) (inj : Function.Injective base)
    (i j : Fin 3) (h : Fits base a b w i) (h' : Fits base a b w j) : i=j := by
  have ne01 := inj.ne (by decide : (0:Fin 3)≠1)
  have ne02 := inj.ne (by decide : (0:Fin 3)≠2)
  have ne12 := inj.ne (by decide : (1:Fin 3)≠2)
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fits,next,prev] at h h'; grind)

private theorem opposite_order (base a b : Fin 3→Palette) (w : Palette) (valid : ∀i,(base i).isSome=true)
    (inj : Function.Injective base) (present : w.isSome=true) (i j : Fin 3)
    (h : Fits base a b w i) (h' : Fits base b a w j) : False := by
  have colors := color_cases base valid inj present
  have ne01 := inj.ne (by decide : (0:Fin 3)≠1)
  have ne02 := inj.ne (by decide : (0:Fin 3)≠2)
  have ne12 := inj.ne (by decide : (1:Fin 3)≠2)
  fin_cases i <;> fin_cases j <;> simp [Fits,next,prev] at h h' <;> grind

def DirectedFit (base a b : Fin 3→Palette) (w : Palette) (s : Fin 3×Bool) : Prop :=
  if s.2 then Fits base b a w s.1 else Fits base a b w s.1

theorem claim3_2_decode (base a b : Fin 3→Palette) (w : Palette) (valid : ∀i,(base i).isSome=true)
    (inj : Function.Injective base) (present : w.isSome=true) {s z : Fin 3×Bool}
    (h : DirectedFit base a b w s) (h' : DirectedFit base a b w z) : s=z := by
  obtain ⟨i,si⟩ := s
  obtain ⟨j,sj⟩ := z
  cases si <;> cases sj
  · exact Prod.ext (same_order base a b w inj i j h h') rfl
  · exact False.elim (opposite_order base a b w valid inj present i j h h')
  · exact False.elim (opposite_order base b a w valid inj present i j h h')
  · exact Prod.ext (same_order base b a w inj i j h h') rfl

end
end ColorfulKK.ThreeColors
