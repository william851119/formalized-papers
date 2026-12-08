import EntropyTuran.Extremal.EdgeLower
import Mathlib.Analysis.MeanInequalities

namespace EntropyTuran.Extremal
open Finset CliquePowers Spectral
open scoped Classical
noncomputable section

/-- The single k-edge realizes the smallest positive blowup density. -/
theorem single_edge_radius (k : ℕ) (pos : 0<k) :
    radius ({univ} : Finset (Finset (Fin k))) k 1 = (k.factorial:ℝ)/(k:ℝ)^k := by
  let A : Finset (Finset (Fin k)) := {univ}
  have hu : Uniform A k := by simp [A,Uniform]
  apply le_antisymm _ (edge_radius_lower hu (singleton_nonempty _) pos)
  rw [radius_one A hu]
  refine csSup_le ?_ ?_
  · exact ⟨0,Or.inl rfl⟩
  rintro z (rfl|⟨w,hw,rfl⟩)
  · positivity
  · have sum : (∑ _ : Fin k, (1:ℝ))=k := by simp
    have kk : 0<(k:ℝ) := Nat.cast_pos.mpr pos
    have am := Real.geom_mean_le_arith_mean univ (fun _ : Fin k=>(1:ℝ)) w
      (fun _ _=>zero_le_one) (sum ▸ kk) (fun i _=>hw.1 i)
    simp only [Real.rpow_one,sum,one_mul,hw.2] at am
    have nn := prod_nonneg (s:=univ) (fun i _=>hw.1 i)
    have high := pow_le_pow_left₀ (Real.rpow_nonneg nn _) am k
    rw [Real.rpow_inv_natCast_pow nn pos.ne'] at high
    simpa [A,div_eq_mul_inv] using mul_le_mul_of_nonneg_left high (Nat.cast_nonneg k.factorial : (0:ℝ)≤_)

theorem blowupSup_gap (F : Family) (k : ℕ) (pos : 0<k) :
    blowupSup F k=0 ∨ (k.factorial:ℝ)/(k:ℝ)^k≤blowupSup F k := by
  by_cases h : ∃n,∃ A : Finset (Finset (Fin n)), allowed F k n A ∧ A.Nonempty
  · obtain ⟨n,A,⟨hu,hf⟩,hne⟩ := h
    exact Or.inr ((edge_radius_lower hu hne pos).trans (radius_le_blowupSup hu hf))
  · left
    apply le_antisymm _ (blowupSup_nonneg F k)
    refine csSup_le ?_ ?_
    · exact ⟨0,Or.inl rfl⟩
    rintro z (rfl|⟨n,A,ha,rfl⟩)
    · exact le_rfl
    · have eq : A=∅ := not_nonempty_iff_eq_empty.mp (fun ne=>h ⟨n,A,ha,ne⟩)
      rw [radius_one A ha.1,eq]
      refine csSup_le ?_ ?_
      · exact ⟨0,Or.inl rfl⟩
      rintro y (rfl|⟨w,_,rfl⟩) <;> simp

end
end EntropyTuran.Extremal
