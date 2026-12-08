import BrownErdosSos.ColorPattern

namespace BrownErdosSos.Packing
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r t : ℕ}

/-- Conditional probability of the required color pattern when the root is blue. -/
def patternProbability (S : Seed V r t) (p : ℝ) :=
  p^(S.J.card-1)*(1-p)^((Fintype.card V).choose t-S.J.card)

omit [Fintype W] in
theorem reserved_inside (S : Seed V r t) (f : V↪W) :
    relabel f S.J⊆(supportOf f).powersetCard t := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
  apply mem_powersetCard.mpr
  exact ⟨map_subset_map.mpr (subset_univ _), (card_map ..).trans (S.uniformJ v hv)⟩

theorem rooted_mean [DecidableEq W] (S : Seed V r t) (root : Finset W) (f : V↪W)
    (rooted : root∈relabel f S.J) (p : ℝ) (hp : 0≤p) (hq : p≤1) :
    mean (iidBits p hp hq (Finset W)) (rootedIndicator S root f)=patternProbability S p := by
  classical
  let U := (supportOf f).powersetCard t
  let A := relabel f S.J
  let R := rootResource f root t
  have sub : A⊆U := reserved_inside S f
  have blues : R.filter (fun z=>z∈A)=A.erase root := by
    ext z
    simp only [R,rootResource,mem_filter,mem_erase]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,sub h.2⟩,h.2⟩⟩
  have reds : R.filter (fun z=>z∉A)=U\A := by
    ext z
    simp only [R,rootResource,mem_filter,mem_erase,mem_sdiff]
    exact ⟨fun h=>⟨h.1.2,h.2⟩,fun h=>⟨⟨fun eq=>h.2 (eq ▸ rooted),h.1⟩,h.2⟩⟩
  have weight (z : Finset W) : bitMass p (wantColor S f z)=if z∈A then p else 1-p := by
    by_cases h : z∈A <;> simp_all [wantColor,A,bitMass]
  change mean _ (fun x=>indicator (matchesPattern R (wantColor S f) x))=_
  rw [mean_pattern]
  change (∏z∈R,bitMass p (wantColor S f z))=_
  have er : (A.erase root).card=A.card-1 := card_erase_of_mem (show root∈A from rooted)
  simp only [weight,prod_ite,prod_const,blues,reds,er,card_sdiff_of_subset sub]
  simp [patternProbability,A,U,supportOf]

theorem patternProbability_mem (S : Seed V r t) {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    0≤patternProbability S p ∧ patternProbability S p≤1 := by
  constructor
  · unfold patternProbability
    positivity
  · exact mul_le_one₀ (pow_le_one₀ hp hq) (pow_nonneg (sub_nonneg.mpr hq) _)
      (pow_le_one₀ (sub_nonneg.mpr hq) (by linarith))

end
end BrownErdosSos.Packing
