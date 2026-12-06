import Nikodym.ParameterKernel
import Nikodym.Extremal

namespace Nikodym
open scoped Classical

variable (K : Type*) [Field K] [Fintype K] {E : Type*} [Field E] [Algebra K E] {d : ℕ}

/-- Maximum cardinality of a matching contained in a geometric variety. -/
noncomputable def varietyIM (V : Set (Fin d → E)) : ℕ :=
  (Finset.univ : Finset (Finset (Fin d → K))).sup fun P ↦ if Nonempty (MatchingIn V P) then P.card else 0

theorem varietyIM_attained (V : Set (Fin d → E)) :
    ∃ P : Finset (Fin d → K), Nonempty (MatchingIn V P) ∧ P.card = varietyIM K V := by
  classical
  let f (P : Finset (Fin d → K)) := if Nonempty (MatchingIn V P) then P.card else 0
  obtain ⟨P,_,hP⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty f
  have eq : varietyIM K V = f P := by simpa [varietyIM, f, Finset.sup'_eq_sup] using hP
  by_cases h : Nonempty (MatchingIn V P)
  · exact ⟨P,h,by simp [eq,f,h]⟩
  · have absurd (p : ↥(∅ : Finset (Fin d → K))) : False := Finset.notMem_empty _ p.property
    exact ⟨∅,⟨⟨fun p ↦ (absurd p).elim, fun p ↦ (absurd p).elim,
        fun p ↦ (absurd p).elim, fun p ↦ (absurd p).elim⟩⟩,by simp [eq,f,h]⟩

/-- Exactly q rational points lie on each geometric line. -/
theorem rational_line_ncard (p v : Fin d → K) (hv : v ≠ 0) :
    {x : Fin d → K | ∃ t : E, liftPoint E x = linePoint (liftPoint E p) (liftPoint E v) t}.ncard =
      Fintype.card K := by
  have eq : {x : Fin d → K | ∃ t : E, liftPoint E x = linePoint (liftPoint E p) (liftPoint E v) t} =
      Set.range (linePoint p v) := by
    ext x
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨s,_,hs⟩ := rational_parameter hv ht
      exact ⟨s,hs⟩
    · rintro ⟨s,rfl⟩
      exact ⟨_,lift_linePoint p v s⟩
  rw [eq,Set.ncard_range_of_injective, Nat.card_eq_fintype_card]
  intro s t h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  exact mul_right_cancel₀ hj (add_left_cancel (congrFun h j))

end Nikodym
