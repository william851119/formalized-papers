import Nikodym.TaylorKernel
import Nikodym.ParameterKernel

/-! The simultaneous Taylor map for the complement of an induced matching. -/

namespace Nikodym
open MvPolynomial
open scoped Classical
noncomputable section
variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] {d : ℕ}

def unmatchedTaylor (P : Finset (Fin d → K)) (D n : ℕ) :
    restrictTotalDegree (Fin d) E D →ₗ[E] (∀ _x : ↥(Pᶜ), restrictTotalDegree (Fin d) E (n-1)) :=
  LinearMap.pi fun x => (taylorExpansion (liftPoint E x.val) n).comp (restrictTotalDegree (Fin d) E D).subtype

theorem mem_unmatchedTaylor_ker (P : Finset (Fin d → K)) (D n : ℕ) (f : restrictTotalDegree (Fin d) E D) :
    f ∈ (unmatchedTaylor P D n).ker ↔
      ∀ x ∉ P, f.val ∈ RingHom.ker (eval (liftPoint E x))^n := by
  change unmatchedTaylor P D n f = 0 ↔ _
  constructor
  · intro hz x hx
    exact (taylorExpansion_eq_zero_iff ..).mp (congrFun hz ⟨x, Finset.mem_compl.mpr hx⟩)
  · intro hj
    funext x
    exact (taylorExpansion_eq_zero_iff ..).mpr (hj x.val (Finset.mem_compl.mp x.property))

omit [Field K] [Algebra K E] in
theorem unmatchedTaylor_dimensions (P : Finset (Fin d → K)) (D n : ℕ) (hn : 0<n) :
    Module.finrank E (restrictTotalDegree (Fin d) E D) = (D+d).choose d ∧
    Module.finrank E (∀ _x : ↥(Pᶜ), restrictTotalDegree (Fin d) E (n-1)) =
      ((Fintype.card K)^d-P.card)*(n+d-1).choose d := by
  refine ⟨finrank_degree_bound E d D, ?_⟩
  rw [Module.finrank_pi_fintype]
  simp [finrank_degree_bound, Finset.card_compl, show n-1+d = n+d-1 by omega]

/-- The literal inequality in §2.2 produces a nonzero truncated-Taylor kernel
element, which vanishes identically on all the geometric matched lines. -/
theorem full_space_polynomial_of_count [Infinite E] (P : Finset (Fin d → K))
    {V : Set (Fin d → E)} (M : MatchingIn V P) (n : ℕ) (hn : 0<n)
    (count : ((Fintype.card K)^d-P.card)*(n+d-1).choose d <
      ((Fintype.card K-1)*n+d-1).choose d) :
    ∃ f : GridPolynomial E d, f ≠ 0 ∧ f.totalDegree < (Fintype.card K-1)*n ∧
      (∀ x ∉ P, f ∈ RingHom.ker (eval (liftPoint E x))^n) ∧
      ∀ p : P, lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p)) f = 0 := by
  let D := (Fintype.card K-1)*n-1
  let T := unmatchedTaylor (E := E) P D n
  have hq : 1 < Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hpos : 0 < (Fintype.card K-1)*n := Nat.mul_pos (by omega) hn
  obtain ⟨src,tgt⟩ := unmatchedTaylor_dimensions (E := E) P D n hn
  have notInj : ¬ Function.Injective T := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [src,tgt,show D+d = (Fintype.card K-1)*n+d-1 by dsimp [D]; omega] at h
    omega
  obtain ⟨x,y,he,ne⟩ := Function.not_injective_iff.mp notInj
  let f := x-y
  have hf : f ∈ T.ker := by change T (x-y) = 0; rw [map_sub, he, sub_self]
  have jets := (mem_unmatchedTaylor_ker P D n f).mp hf
  have nonzero : f.val ≠ 0 := fun eq => sub_ne_zero.mpr ne (Subtype.ext eq)
  have deg : f.val.totalDegree < (Fintype.card K-1)*n :=
    ((mem_restrictTotalDegree ..).mp f.property).trans_lt (by dsimp [D]; omega)
  exact ⟨f.val, nonzero, deg, jets, fun p => lineRestriction_vanish_of_jets V P M p n hn f.val deg
    (fun x hx _ => (show (RingHom.ker (eval (liftPoint E x)))^n ≤ localJetIdeal (vanishingIdeal V) (liftPoint E x) n from le_sup_left) (jets x hx))⟩

end
end Nikodym
