import TightJoints.Structural.CommonLine
import TightJoints.Structural.Arrangement
import TightJoints.Structural.Singleton

namespace TightJoints.Structural
open KKEntropy.Joints
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

/-- Lemma 4.2. All the transverse hyperplanes at two joints on a common
marked line coincide in a tight configuration. -/
theorem lemma4_2 {M : ℝ} (tight : Tight C M) (hd : 0<d) : ShareAll C := by
  rcases eq_or_lt_of_le tight.range with eq|nontrivial
  · exact shareAll_singleton (eq ▸ tight)
  obtain ⟨pr⟩ := exists_precision hd nontrivial
  intro p q i j common
  obtain ⟨n,f,a,top⟩ := exists_top_layer tight hd pr p i
  obtain ⟨data⟩ := transport_top top common
  exact sharing_from_layer tight hd nontrivial top data

/-- Theorem 1.3, over every field. Simultaneous equality in the sharp
point and line counts forces an integral parameter and an arrangement of
that many hyperplanes in general position, with the prescribed intersections. -/
theorem theorem1_3 {M : ℝ} (tight : Tight C M) (hd : 0<d) :
    ∃ (m : ℕ) (H : Finset (Set (Fin d→K))),M=m ∧ H.card=m ∧ Arrangement C H :=
  classification_of_shared tight hd (lemma4_2 tight hd)

end
end TightJoints.Structural
