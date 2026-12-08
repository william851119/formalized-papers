import EntropyTuran.Tents.ExpandedComplete
import EntropyTuran.Tents.ExpandedRatio
import EntropyTuran.Tents.RelaxationProduct
import EntropyTuran.Tents.TentDensity

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Extremal Expanded Finset Real
open scoped Classical
noncomputable section

/-- Theorem 8.3. Under (8.1), the Turán density of the expanded-core pattern
is the blowup density of the complete k-graph on r vertices. -/
theorem theorem8_3 {k r s : ℕ} (hs : 0<s) (sk : s<k) (kr : k≤r)
    (cond : (∑j∈range (s-1),((j+1:ℕ):ℝ)/((r:ℝ)-(j+1:ℕ)))≤(k-s:ℕ)) :
    turanDensity (singlePattern (pattern s r k)) k = Spectral.radius (completeEdges r k) k 1 ∧
    turanDensity (singlePattern (pattern s r k)) k = (r.descFactorial k:ℝ)/(r:ℝ)^k := by
  let F := singlePattern (pattern s r k)
  have uf : ∀n A,F n A→Uniform A k := singlePattern_uniform (extension_uniform _ (facets_size hs sk kr))
  have lower : Spectral.radius (completeEdges r k) k 1 ≤ turanDensity F k := by
    rw [theorem1_5 F k uf]
    exact radius_le_blowupSup (complete_uniform r k) ((singlePattern_homFree ..).mpr (complete_free hs sk kr))
  have upper : turanDensity F k ≤ (r.descFactorial k:ℝ)/(r:ℝ)^k := by
    rw [theorem1_5 F k uf]
    apply csSup_le (s:=Spectral.radiusValues k (Extremal.allowed F k)) ⟨0,Or.inl rfl⟩
    rintro _ (rfl|⟨n,G,⟨uni,free⟩,rfl⟩)
    · positivity
    let j : Fin k := ⟨0,by omega⟩
    apply (Spectral.scores_le_iff (A:=G) zero_lt_one j (by positivity)).mp
    intro P symm
    rw [←ratio_product P symm j]
    exact relaxation_product hs sk kr cond (ratio P) (ratio_last P) (fun i=>(ratio_positive P i).le)
      (lemma8_4 P symm hs sk kr uni ((singlePattern_homFree ..).mp free))
  have complete := complete_density_lower (by omega : 0<k) kr
  exact ⟨le_antisymm (upper.trans complete) lower,le_antisymm upper (complete.trans lower)⟩

end
end EntropyTuran.Tents
