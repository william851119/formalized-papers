import ConvexHoles.Questions
import ConvexHoles.EllipticExample
import ConvexHoles.QuarterGood

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The refined quarter-bin count yields the printed five-dimensional bound
using the paper's elliptic (1,4)-sequence and its Horton construction. -/
theorem printed_dimension_five_bound : printedDimensionFiveBound := by
  obtain ⟨X,seq⟩ := elliptic_four_sequence
  unfold printedDimensionFiveBound guaranteedSize
  apply csSup_le'
  rintro l ⟨N,guarantee⟩
  let m := max N 2
  have high : 1<m := by dsimp [m]; omega
  have net := sequence_to_net seq high
  obtain ⟨Y,card,binary,_⟩ := binary_reindex (by decide : 0<5) net.toAlmostNet net.cube
    (by positivity) (by norm_num) (by norm_num)
  have good := five_exact_good (Y:=Y) (by simpa only [pow_one] using binary)
  have hf := theorem_eleven (d:=4) (by decide : 0<61) good
  obtain ⟨g,_,gp,sz,preserve⟩ := general_position_perturb _ (by decide : 0<5) (by norm_num : (0:ℝ)<1)
  have size : N≤(univ.map g).card := by
    rw [sz,hortonPoint_image_card,card,net.size]
    exact (le_max_left N 2).trans Nat.lt_two_pow_self.le
  obtain ⟨A,hA,hole⟩ := guarantee _ size gp
  by_contra! large
  have le : 2^4*61+1 ≤ A.card := by omega
  exact ((preserve _ hf).of_le le).no_hole rfl hole

end
end ConvexHoles
