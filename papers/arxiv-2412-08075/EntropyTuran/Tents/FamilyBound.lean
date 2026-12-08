import EntropyTuran.Tents.UnionCriterion

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy EntropyTuran.Extremal Finset Real
open scoped Classical
noncomputable section

def completeEdges (r k : ℕ) : Finset (Finset (Fin r)) := (univ : Finset (Fin r)).powersetCard k

theorem complete_uniform (r k : ℕ) : Uniform (completeEdges r k) k := fun _ h => (mem_powersetCard.mp h).2

theorem complete_density_lower {r k : ℕ} (hk : 0 < k) (rk : k ≤ r) :
    (r.descFactorial k : ℝ) / (r : ℝ)^k ≤ Spectral.radius (completeEdges r k) k 1 := by
  letI : Nonempty (Fin r) := ⟨⟨0,hk.trans_le rk⟩⟩
  have le := uniform_radius_lower (complete_uniform r k)
  simpa only [completeEdges,card_powersetCard,card_univ,Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] using le

theorem union_density_upper (F : Family) {k r : ℕ} (hk : 0 < k) (rk : k ≤ r)
    (uf : ∀ n A,F n A → Uniform A k) (hyp : UnionCondition F k r) :
    turanDensity F k ≤ (r.descFactorial k : ℝ)/(r:ℝ)^k := by
  rw [theorem1_5 F k uf]
  refine csSup_le (s:=Spectral.radiusValues k (Extremal.allowed F k)) ⟨0,Or.inl rfl⟩ ?_
  rintro x (rfl|⟨n,G,⟨uni,free⟩,rfl⟩)
  · positivity
  · let j : Fin k := ⟨0,hk⟩
    rw [←Spectral.proposition5_4 G (by norm_num : (0:ℝ)<1) j]
    apply csSup_le (s:=insert 0 {y | ∃ P : Law (Ordered G k), Spectral.Symmetric P ∧
      exp (Spectral.logScore 1 j P)=y}) ⟨0,Set.mem_insert _ _⟩
    rintro y (rfl|⟨P,symm,rfl⟩)
    · positivity
    · exact comparison_from_cutoffs P symm j rk (union_cap F hyp uni free)

/-- Theorem 8.1, for arbitrary (possibly infinite) families of forbidden
k-graphs. The premise concerns the extensions of the actual unions. -/
theorem theorem8_1 (F : Family) {k r : ℕ} (hk : 0 < k) (rk : k ≤ r)
    (uf : ∀ n A,F n A → Uniform A k) (hyp : UnionCondition F k r) :
    turanDensity F k ≤ Spectral.radius (completeEdges r k) k 1 :=
  (union_density_upper F hk rk uf hyp).trans (complete_density_lower hk rk)

end
end EntropyTuran.Tents
