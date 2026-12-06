import Nikodym.MainTheorem

namespace Nikodym
open Filter
open scoped Classical
universe u

/-- Largest complement of a strong Nikodym set. -/
noncomputable def maxStrongDeficit (K : Type*) [Field K] [Fintype K] (d : ℕ) : ℕ :=
  (Finset.univ : Finset (Set (Point K d))).sup fun N ↦ if IsNikodym N then Nᶜ.ncard else 0

theorem strong_deficit_le_IM (K : Type*) [Field K] [Fintype K] (d : ℕ) :
    maxStrongDeficit K d ≤ IM K d := by
  classical
  apply Finset.sup_le
  intro N _
  by_cases h : IsNikodym N
  · simpa [h] using weak_complement_le_IM N (fun x _ ↦ h x)
  · simp [h]

theorem le_maxStrongDeficit {K : Type*} [Field K] [Fintype K] {d : ℕ}
    (N : Set (Point K d)) (hN : IsNikodym N) : Nᶜ.ncard ≤ maxStrongDeficit K d := by
  classical
  simpa [maxStrongDeficit,hN] using
    (Finset.le_sup (s := Finset.univ) (f := fun T : Set (Point K d) ↦ if IsNikodym T then Tᶜ.ncard else 0)
      (Finset.mem_univ N))

/-- The logarithmic exponent of the extremal strong deficit tends to the sharp
exponent along the primes, in epsilon-threshold form. -/
theorem sharp_prime_exponent (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      |Real.log (maxStrongDeficit (ZMod q) d) / Real.log q - upperExponent d| < ε := by
  have half : 0 < ε/2 := by linarith
  obtain ⟨Q,_,construct⟩ := (finite_field_nikodym.{0} d hd).2 (ε/2) half
  have grow : Tendsto (fun q : ℕ ↦ (q:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop half).comp tendsto_natCast_atTop_atTop
  obtain ⟨Q',hQ'⟩ := (tendsto_atTop_atTop.mp grow) (upperConstant d : ℝ)
  refine ⟨max Q Q',?_⟩
  intro q prime hq
  have pos : (0:ℝ) < q := by exact_mod_cast prime.out.pos
  have logpos := Real.log_pos (show 1 < (q:ℝ) by exact_mod_cast prime.out.one_lt)
  let D : ℝ := maxStrongDeficit (ZMod q) d
  let a := upperExponent d
  obtain ⟨N,hN,low⟩ := construct q ((le_max_left _ _).trans hq)
  have total : (N.ncard:ℝ) + Nᶜ.ncard = (q:ℝ)^d := by
    simpa [Point,Nat.card_eq_fintype_card] using congrArg (fun n : ℕ ↦ (n:ℝ)) N.ncard_add_ncard_compl
  have leD : (Nᶜ.ncard:ℝ) ≤ D := by dsimp [D]; exact_mod_cast le_maxStrongDeficit N hN
  have lower : (q:ℝ)^(a-ε/2) ≤ D := by dsimp [a]; linarith
  have upper : D ≤ (q:ℝ)^(a+ε/2) := calc
    D ≤ (IM (ZMod q) d:ℝ) := by dsimp [D]; exact_mod_cast strong_deficit_le_IM (ZMod q) d
    _ ≤ upperConstant d*(q:ℝ)^a := by simpa only [ZMod.card] using induced_matching_upper (ZMod q) d
    _ ≤ (q:ℝ)^(ε/2)*(q:ℝ)^a := mul_le_mul_of_nonneg_right (hQ' q ((le_max_right _ _).trans hq)) (by positivity)
    _ = _ := by rw [← Real.rpow_add pos,add_comm]
  have Dpos := (Real.rpow_pos_of_pos pos _).trans_le lower
  have lo := (le_div_iff₀ logpos).mpr ((Real.rpow_le_iff_le_log pos Dpos).mp lower)
  have hi := (div_le_iff₀ logpos).mpr ((Real.le_rpow_iff_log_le Dpos pos).mp upper)
  change |Real.log D / Real.log q - a| < ε
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Uniform density convergence for weak Nikodym sets through all finite field sizes. -/
theorem weak_density_one (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (K : Type u) [Field K] [Fintype K], Q ≤ Fintype.card K →
      ∀ N : Set (Point K d), IsWeakNikodym N → |(N.ncard:ℝ)/(Fintype.card K:ℝ)^d-1| < ε := by
  let loss := 2*(1/2:ℝ)^d
  have lossPos : 0 < loss := by dsimp [loss]; positivity
  have tends : Tendsto (fun q : ℕ ↦ (upperConstant d:ℝ)*(q:ℝ)^(-loss)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (upperConstant d:ℝ))).mul
      ((tendsto_rpow_neg_atTop lossPos).comp tendsto_natCast_atTop_atTop)
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (tends.eventually (gt_mem_nhds hε))
  refine ⟨Q,?_⟩
  intro K _ _ size N hN
  let q : ℝ := Fintype.card K
  have qp : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α := K)
  have qd : 0 < q^d := pow_pos qp d
  have bound := weak_nikodym_lower K d N hN
  have upper : (N.ncard:ℝ) ≤ q^d := by
    have le := Set.ncard_le_ncard (Set.subset_univ N)
    dsimp [q]
    exact_mod_cast (show N.ncard ≤ (Fintype.card K)^d by simpa [Point,Nat.card_eq_fintype_card] using le)
  have power : q^upperExponent d = q^(-loss)*q^d := by
    rw [← Real.rpow_natCast q d,← Real.rpow_add qp]
    congr 1
    dsimp [upperExponent,loss]
    ring
  have deficit : q^d - upperConstant d*(q^(-loss)*q^d) ≤ N.ncard := power ▸ bound
  have small := mul_lt_mul_of_pos_right (hQ (Fintype.card K) size) qd
  change (upperConstant d:ℝ)*q^(-loss)*q^d < ε*q^d at small
  change |(N.ncard:ℝ)/q^d-1| < ε
  apply abs_lt.mpr
  constructor
  · have low : 1-ε < (N.ncard:ℝ)/q^d := (lt_div_iff₀ qd).mpr (by nlinarith only [deficit,small])
    linarith
  · have hi : (N.ncard:ℝ)/q^d ≤ 1 := (div_le_one qd).mpr upper
    linarith

end Nikodym
