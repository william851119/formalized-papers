import GraphPolyNormal.ReverseLaw
import GraphPolyNormal.SubdivisionReversal

namespace GraphPolyNormal.Subdivision
open Matrix Polynomial SimpleGraph Filter
open scoped Classical
noncomputable section

theorem normal_of_reversal {V : ℕ→Type*} [∀n,Fintype (V n)] [∀n,DecidableEq (V n)]
    (G : (n:ℕ)→SimpleGraph (V n)) [∀n,DecidableRel (G n).Adj] (tree : ∀n,(G n).IsTree)
    (grows : Tendsto (fun n=>Fintype.card (V n)) atTop atTop)
    (reverse : ∀n,matchingPolynomial (graph (G n))=(unsignedRow ((G n).lapMatrix ℝ).charpoly).reverse) :
    Normal (fun n=>matchingPolynomial (graph (G n))) := by
  let P n := unsignedRow ((G n).lapMatrix ℝ).charpoly
  have coeff (n k) : 0≤(P n).coeff k := by
    obtain ⟨m,hm⟩ := Graphs.natural_spectral _ _ (Graphs.lap_integral (G n))
      ((G n).posSemidef_lapMatrix ℝ) k
    dsimp only [P]
    rw [hm]
    positivity
  have split (n) : (P n).Splits :=
    unsignedRow_splits ((G n).isHermitian_lapMatrix ℝ).splits_charpoly
  have total (n) : 0<(P n).eval 1 := by
    let H := (G n).posSemidef_lapMatrix ℝ
    apply row_eval_positive (c:=1) H.isHermitian.eigenvalues zero_lt_one H.eigenvalues_nonneg
    simpa only [C_1,one_mul] using Graphs.spectral_factors _ H.isHermitian
  simpa only [reverse] using normal_reverse split coeff total (Graphs.corollary4_2 G tree grows)

end
end GraphPolyNormal.Subdivision
