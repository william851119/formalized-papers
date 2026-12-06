import Nikodym.RadicalFacts
import Nikodym.RadicalMonomials
import Nikodym.RadicalArithmetic
import Nikodym.AsymptoticLower

/-! The product construction, specialized throughout to the integral multiquadratic order. -/

namespace Nikodym

noncomputable def multiquadraticData (p : ℕ → ℕ) (n : ℕ)
    (hp : ∀ i < n, 1 ≤ p i) (h : IndependentRadicands p n) :
    FixedOrderData (BasisIndex n) (radicalOrder p n) (2^n) where
  basis := radicalBasis p n
  card_basis := card_basisIndex n
  embeddings := radicalEmbeddings p n
  trace := towerTrace p n
  integral_trace := integral_radical_trace p n
  positive_square := positive_radical_square p n h
  basisBound := (∏ i ∈ Finset.range n, p i : ℕ)
  one_le_bound := by
    exact_mod_cast Finset.one_le_prod' (fun i hi ↦ hp i (Finset.mem_range.mp hi))
  conjugate_bound s j := radicalBasis_bound _ _ hp (signNumbering n s) j

private def extendTuple {m : ℕ} (p : Fin m → ℕ) (i : ℕ) := if hi : i < m then p ⟨i,hi⟩ else 1

private theorem suitable_tuple {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i, 1 < p i ∧ Squarefree (p i)) (cop : Pairwise (fun i j ↦ (p i).Coprime (p j))) :
    IndependentRadicands (extendTuple p) m := by
  apply independentRadicands_of_coprime_squarefree
  · intro i hi
    simpa [extendTuple,hi] using (hp ⟨i,hi⟩).1
  · intro i hi
    simpa [extendTuple,hi] using (hp ⟨i,hi⟩).2
  · intro i hi j hj ne
    simpa [extendTuple,hi,hj] using cop (show (⟨i,hi⟩ : Fin m) ≠ ⟨j,hj⟩ by exact fun eq ↦ ne (congrArg Fin.val eq))

private theorem residue_reduction {m : ℕ} (p : Fin m → ℕ) (q : ℕ) [Fact q.Prime]
    (hp : ∀ i < m, 1 ≤ extendTuple p i) (indep : IndependentRadicands (extendTuple p) m)
    (squares : ∀ i, IsSquare (p i : ZMod q)) :
    AdmitsReduction (multiquadraticData (extendTuple p) m hp indep) q := by
  choose u hu using squares
  let v (i : ℕ) : ZMod q := if hi : i < m then u ⟨i,hi⟩ else 1
  have hv (i : ℕ) : v i^2 = extendTuple p i := by
    by_cases hi : i < m
    · simpa [v,extendTuple,hi,pow_two] using (hu ⟨i,hi⟩).symm
    · simp [v,extendTuple,hi]
  refine ⟨radicalReduction (extendTuple p) v hv m,?_⟩
  exact radical_norm_lift _ _ indep q v hv

/-- Lemma 3.1, including its sharper planar exponent 3/2−2/h. -/
theorem plane_multiquadratic_matching {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i, 1 < p i ∧ Squarefree (p i)) (cop : Pairwise (fun i j ↦ (p i).Coprime (p j))) :
    ∃ c > (0:ℝ), ∀ (q : ℕ) [Fact q.Prime], Odd q →
      (∀ i, (p i : ZMod q) ≠ 0 ∧ IsSquare (p i : ZMod q)) →
      c*(q:ℝ)^(3/(2:ℝ)-2/(2:ℝ)^m) ≤ (productIM (ZMod q) 2:ℝ) := by
  have gt (i : ℕ) (hi : i < m) : 1 ≤ extendTuple p i := by
    simpa [extendTuple,hi] using (hp ⟨i,hi⟩).1.le
  have I := suitable_tuple p hp cop
  obtain ⟨c,hc,sharp⟩ := fixed_order_data_plane (multiquadraticData _ m gt I) (by positivity)
  refine ⟨c,hc,fun q _ _ residue ↦ ?_⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using sharp q (residue_reduction p q gt I (fun i ↦ (residue i).2))

/-- Lemma 3.4. The uniform constant depends on the tuple and dimension. -/
theorem multiquadratic_fixed_tuple (k : ℕ) : FixedTupleLower k := by
  intro m _ p hp cop
  have gt (i : ℕ) (hi : i < m) : 1 ≤ extendTuple p i := by
    simpa [extendTuple,hi] using (hp ⟨i,hi⟩).1.le
  have I := suitable_tuple p hp cop
  obtain ⟨c,hc,est⟩ := fixed_order_data_mixed (multiquadraticData _ m gt I) (by positivity) k
  refine ⟨c,hc,fun q _ _ residue ↦ ?_⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using est q (residue_reduction p q gt I (fun i ↦ (residue i).2))

/-- Theorem 1.3 for all sufficiently large prime fields, with the full ε quantifier. -/
theorem product_matching_lower (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      (q:ℝ)^((k:ℝ)+1-(1/2:ℝ)^k-ε) ≤ (productIM (ZMod q) (k+1):ℝ) :=
  prime_asymptotic_lower k (fun _ ↦ multiquadratic_fixed_tuple k) ε hε

/-- The constructive half of Theorem 1.1 for each dimension at least two. -/
theorem nikodym_construction (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      ∃ N : Set (Point (ZMod q) (k+1)), IsNikodym N ∧
        (N.ncard:ℝ) ≤ (q:ℝ)^(k+1) - (q:ℝ)^((k:ℝ)+1-(1/2:ℝ)^k-ε) :=
  prime_asymptotic_nikodym k hk (multiquadratic_fixed_tuple k) ε hε

end Nikodym
