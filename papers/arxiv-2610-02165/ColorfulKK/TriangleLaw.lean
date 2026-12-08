import ColorfulKK.TriangleEntropy
import ColorfulKK.PlaneTriangles

namespace ColorfulKK
open Finset CliquePowers CliquePowers.Entropy Triangle
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

theorem palette_of_triangle_law (P : Law (Ω G)) : 3≤r := by
  obtain ⟨x,_⟩ := support_nonempty P
  obtain ⟨⟨a,b,c⟩,_,_,_,h₁,h₂,h₃,n₁,n₂,n₃⟩ := G.rainbowEquiv x
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp h₂
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp h₃
  have ij : i≠j := by rintro rfl; exact n₁ (hi.trans hj.symm)
  have ik : i≠k := by rintro rfl; exact n₂ (hi.trans hk.symm)
  have jk : j≠k := by rintro rfl; exact n₃ (hj.trans hk.symm)
  have bound := card_le_univ ({i,j,k} : Finset (Fin r))
  simpa [ij,ik,jk] using bound

/-- The source formulation quantifies over every palette. Its lower bound of
three colors already follows from the existence of the triangle law. -/
theorem theorem1_3_all (P : Law (Ω G)) (sym : G.Symmetric P) :
    2*bits P≤3*bits (push P (G.pair 0 1))+Real.logb 2 (((r:ℝ)-2)/r) :=
  theorem1_3 G (palette_of_triangle_law G P) P sym

end
end ColorfulKK
