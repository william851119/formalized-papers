import Nikodym.LowerConstruction

/-! The sharper box criterion in Fact 3 and the planar specialization preceding §3.3. -/
namespace Nikodym

theorem multiquadratic_box_injective (p : ℕ → ℕ) (m : ℕ) (hp : ∀ i < m, 1 ≤ p i)
    (hi : IndependentRadicands p m) (q : ℕ) (u : ℕ → ZMod q) (roots : ∀ i, u i^2 = p i)
    (T : ℝ) (small : 2*((2^m:ℕ):ℝ)*((∏ i ∈ Finset.range m, p i : ℕ):ℝ)*T <
      (q:ℝ)^(1/((2^m:ℕ):ℝ))) :
    (coeffBox (radicalBasis p m) T).InjOn (radicalReduction p u roots m) := by
  intro a ha b hb eq
  apply sub_eq_zero.mp
  apply radical_norm_lift p m hi q u roots _ (by simp [eq])
  intro s
  let O := multiquadraticData p m hp hi
  have bound (z : radicalOrder p m) (hz : z ∈ coeffBox (radicalBasis p m) T) :
      |radicalEmbeddings p m s z| ≤ ((2^m:ℕ):ℝ)*((∏ i ∈ Finset.range m, p i : ℕ):ℝ)*T := by
    simpa only [card_basisIndex] using embedding_bound (radicalBasis p m) (radicalEmbeddings p m s)
      _ T (fun j ↦ O.conjugate_bound s j) hz
  rw [map_sub]
  exact ((abs_sub _ _).trans ((add_le_add (bound a ha) (bound b hb)).trans_eq (by ring))).trans_lt small

theorem all_primes_plane (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      (q:ℝ)^(3/2-ε) ≤ (productIM (ZMod q) 2:ℝ) := by
  have plane : FixedTupleLower 1 := by
    intro m hm p hp cop
    obtain ⟨c,hc,est⟩ := plane_multiquadratic_matching p hp cop
    refine ⟨c,hc,fun q prime odd residue ↦ ?_⟩
    apply le_trans _ (est q odd residue)
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast prime.out.one_le)
    norm_num only [Nat.cast_one, pow_one]
    have one : (0:ℝ) ≤ ((2:ℝ)^m)⁻¹ := by positivity
    simp only [div_eq_mul_inv]
    linarith
  have bound := prime_asymptotic_lower 1 (fun _ ↦ plane) ε hε
  norm_num at bound
  exact bound

end Nikodym
