import Kakeya.ThreeDimensional

/-! Exact codimension of the four pointwise conditions in the simple three-dimensional proof. -/

namespace Kakeya
open MvPolynomial
noncomputable section
variable {F : Type*} [Field F] [Fintype F]

theorem simpleJet_surjective (p : Fin 3 → F) : Function.Surjective (simpleJet p) := by
  classical
  intro a
  let f : Poly (Fin 3) F := C (a none) + ∑ i : Fin 3, C (a (some i))*(X i - C (p i))
  have d : f.totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans (max_le (by simp) _)
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C,Nat.zero_add]
    exact (totalDegree_sub ..).trans (max_le (by simp) (by simp))
  have member : f ∈ simpleSpace F (Fintype.card F) := by
    intro m hm
    have dt : m.degree ≤ 1 := (le_totalDegree hm).trans d
    have q := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial F)
    exact ⟨by omega,fun i ↦ (Finsupp.le_degree i.succ m).trans_lt (dt.trans_lt q)⟩
  refine ⟨⟨f,member⟩,?_⟩
  have trans : shift p f = C (a none) + ∑ i : Fin 3, C (a (some i))*X i := by
    simp [f,shift]
  funext j
  change eval p (hasse (jetExponent j) f) = a j
  rw [eval_hasse,trans,coeff_add,coeff_sum]
  cases j with
  | none => simp [jetExponent,coeff_C_mul,coeff_X']
  | some i =>
    have ne : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro eq
      have bad := congrArg (fun m : Fin 3 →₀ ℕ ↦ m i) eq
      simp at bad
    simp [jetExponent,coeff_C_mul,coeff_X',Finsupp.single_eq_single_iff,ne]

/-- At a single point the double-vanishing subspace has codimension exactly four. -/
theorem simpleJet_codimension (p : Fin 3 → F) :
    Module.finrank F (simpleSpace F (Fintype.card F) ⧸ LinearMap.ker (simpleJet p)) = 4 := by
  rw [((simpleJet p).quotKerEquivOfSurjective (simpleJet_surjective p)).finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  simp

end
end Kakeya
