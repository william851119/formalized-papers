import ConvexHoles.HoleCount
import Mathlib.Data.Fintype.Powerset

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- A finite ordered triple-coloring contains two consecutive triples
of the same color. A pair records the colors that can precede it. -/
theorem consecutive_triples {I : Type*} [Fintype I] [LinearOrder I] (many : 16<Fintype.card I)
    (color : I → I → I → Bool) :
    ∃ a b c d : I,a<b ∧ b<c ∧ c<d ∧ color a b c=color b c d := by
  by_contra none
  let pairs (i j : I) : Finset Bool := univ.filter fun v => ∃ h : I, h < i ∧ color h i j=v
  have diff {i j k : I} (ij : i<j) (jk : j<k) : pairs i j≠pairs j k := by
    intro e
    have hit : color i j k∈pairs j k := mem_filter.mpr ⟨mem_univ _,i,ij,rfl⟩
    rw [←e] at hit
    obtain ⟨h,hi,col⟩ := (mem_filter.mp hit).2
    exact none ⟨h,i,j,k,hi,ij,jk,col⟩
  let signatures (i : I) : Finset (Finset Bool) := univ.filter fun e => ∃ j : I, j < i ∧ pairs j i=e
  have ne {i j : I} (lt : i<j) : signatures i≠signatures j := by
    intro e
    have hit : pairs i j∈signatures j := mem_filter.mpr ⟨mem_univ _,i,lt,rfl⟩
    rw [←e] at hit
    obtain ⟨h,hi,same⟩ := (mem_filter.mp hit).2
    exact diff hi lt same
  have inj : Function.Injective signatures := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact (ne h e).elim
    · exact h
    · exact (ne h e.symm).elim
  have count := Fintype.card_le_of_injective signatures inj
  have small : Fintype.card (Finset (Finset Bool))=16 := by simp
  omega

end
end ConvexHoles
