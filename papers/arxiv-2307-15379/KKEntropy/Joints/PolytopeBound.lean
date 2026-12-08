import KKEntropy.Joints.PolytopeMean
import KKEntropy.Joints.PolytopeUniform

namespace KKEntropy.Joints
open MeasureTheory
noncomputable section
variable {d : ℕ}

/-- Lemma 3.9, including the exact volume and all equality conditions. -/
theorem lemma3_9 {β : Fin d→ℝ} (hd : 0<d) (hβ : ∀ i, β i≤1) :
    polyVolume β 1≤polyVolume (fun _ : Fin d => mean β) 1 ∧
    polyVolume (fun _ : Fin d => mean β) 1=
      (if 0<mean β then ∏ j : Fin d, ((mean β)⁻¹+(j.val:ℝ))⁻¹ else 0) ∧
    (0<mean β → (polyVolume β 1=polyVolume (fun _ : Fin d => mean β) 1 ↔ ∀ i, β i=mean β)) := by
  obtain ⟨le,equal⟩ := mean_volume hd hβ
  refine ⟨le,?_,equal⟩
  by_cases pos : 0<mean β
  · rw [if_pos pos]
    apply uniform_volume pos
    apply (div_le_iff₀ (Nat.cast_pos.mpr hd : (0:ℝ)<d)).mpr
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hβ i)
  · rw [if_neg pos]
    exact polyVolume_zero_of_nonpos (i := ⟨0,hd⟩) (le_of_not_gt pos)

/-- Positive-mean specialization used in the sharp joints estimate. -/
theorem lemma3_9_bound {β : Fin d→ℝ} (hd : 0<d) (hβ : ∀ i, β i≤1) (pos : 0<mean β) :
    polyVolume β 1 ≤ ∏ j : Fin d, ((mean β)⁻¹+(j.val:ℝ))⁻¹ := by
  obtain ⟨le,e,_⟩ := lemma3_9 hd hβ
  simpa only [e,if_pos pos] using le

end
end KKEntropy.Joints
