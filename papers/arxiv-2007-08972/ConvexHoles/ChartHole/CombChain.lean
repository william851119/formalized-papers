import ConvexHoles.ChartHole.CombChainSelect
import ConvexHoles.ChartHole.Chain

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- A sufficiently large one-sided collection of small height-prefix branches
has an empty polytope with any prescribed number of vertices. -/
theorem comb_clean_hole {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Z : E →L[ℝ] ℝ) (T : Finset E) (rank : E → ℕ) (D M k : ℕ) (hk : 0<k)
    (size : combThreshold D M k < T.card)
    (columns : ∀ x, (T.filter (fun e => X e=x)).card ≤ D)
    (layers : ∀ r, (T.filter (fun e => rank e=r)).card ≤ M)
    (ordered : ∀ a ∈ T, ∀ b ∈ T, rank a<rank b → Z a<Z b)
    (chord : CombChord X Z T rank) :
    ∃ A, A.card=k ∧ CleanHole T A := by
  classical
  obtain ⟨p,sub,mono,top,below⟩ := comb_select X Z T rank D M k size columns layers ordered chord
  have inj : Function.Injective p := fun a b eq => mono.injective (congrArg X eq)
  refine ⟨univ.image p,by rw [card_image_of_injective _ inj]; simp,?_⟩
  apply chain_clean_hole X Z p T hk sub mono
  · intro i j l ij jl
    have b := below i l (ij.trans jl) _ (sub j) (mono ij) (mono jl)
    change 0 < (X (p j)-X (p i))*(Z (p l)-Z (p i))-(Z (p j)-Z (p i))*(X (p l)-X (p i))
    linarith only [b]
  · intro i j next u hu iu uj
    exact below i j (show i<j from by change i.val<j.val; omega) u hu iu uj
  · exact top

end
end ConvexHoles
