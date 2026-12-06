import Nikodym.PrimeScale
import Nikodym.ResidueFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The final choice of number-field degree, residue family, and threshold in §3.3. -/

open Filter
namespace Nikodym

/-- The radius-independent estimate supplied by the fixed-order construction in k+1 dimensions. -/
def FixedTupleLower (k : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ p : Fin m → ℕ,
    (∀ i, 1 < p i ∧ Squarefree (p i)) → Pairwise (fun i j => (p i).Coprime (p j)) →
    ∃ c > (0:ℝ), ∀ (q : ℕ) [Fact q.Prime], Odd q →
      (∀ i, (p i : ZMod q) ≠ 0 ∧ IsSquare (p i : ZMod q)) →
      c*(q:ℝ)^((k:ℝ)+1-(1/2:ℝ)^k-((k:ℝ)+2)/(2:ℝ)^m) ≤ (productIM (ZMod q) (k+1):ℝ)

private theorem small_loss (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ((k:ℝ)+2)/(2:ℝ)^m ≤ ε/2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*((k:ℝ)+2)/ε)
  have mpos : 0 < m := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hm
    linarith [show 0 ≤ 2*((k:ℝ)+2)/ε by positivity]
  refine ⟨m,mpos,?_⟩
  have pow : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast m.lt_two_pow_self.le
  apply (div_le_iff₀ (by positivity)).mpr
  have := (div_lt_iff₀ hε).mp hm
  nlinarith [mul_le_mul_of_nonneg_right pow hε.le]

private theorem finite_lower_constant {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ x, 0 < f x) :
    ∃ c > (0:ℝ), ∀ x, c ≤ f x := by
  classical
  let S := insert 1 (Finset.univ.image f)
  have hn : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hn, ?_, fun i ↦ Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩
  have hm := S.min'_mem hn
  rcases Finset.mem_insert.mp hm with h | h
  · rw [h]; norm_num
  · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
    exact hx ▸ hf x

/-- The finite family from Proposition 3.2 and the fixed-order lower bound imply
the epsilon formulation in Theorem 1.3. -/
theorem prime_asymptotic_lower (k : ℕ) (fixed : 0 < k → FixedTupleLower k) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      (q:ℝ)^((k:ℝ)+1-(1/2:ℝ)^k-ε) ≤ (productIM (ZMod q) (k+1):ℝ) := by
  classical
  by_cases hk : k = 0
  · subst k
    refine ⟨1,by decide,?_⟩
    intro q prime hq
    have bound := Real.rpow_le_one_of_one_le_of_nonpos (x := (q:ℝ)) (by exact_mod_cast hq) (neg_nonpos.mpr hε.le)
    have one : (1:ℝ) ≤ productIM (ZMod q) (0+1) := by exact_mod_cast one_le_productIM (ZMod q) 0
    simpa using bound.trans one
  obtain ⟨m,hm,loss⟩ := small_loss k ε hε
  obtain ⟨F,good,cover⟩ := exists_residue_family m
  choose f hf hb using fun p : F ↦ fixed (Nat.pos_of_ne_zero hk) m hm p.val
    (good p.val p.property).1 (good p.val p.property).2
  obtain ⟨c,hc,hmin⟩ := finite_lower_constant f hf
  have converges : Tendsto (fun q : ℕ ↦ (q:ℝ)^(-(ε/2))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < ε/2)).comp tendsto_natCast_atTop_atTop
  have coefficients : ∀ᶠ q : ℕ in atTop, (q:ℝ)^(-(ε/2)) < c := converges.eventually (gt_mem_nhds hc)
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (cover.and coefficients)
  refine ⟨max Q 3, by omega, ?_⟩
  intro q hq cutoff
  have prime : q.Prime := hq.out
  obtain ⟨pick,coeff⟩ := hQ q (le_trans (le_max_left _ _) cutoff)
  obtain ⟨p,hp,res⟩ := pick prime
  let a := (k:ℝ)+1-(1/2:ℝ)^k
  let t := ((k:ℝ)+2)/(2:ℝ)^m
  have qpos : 0 < (q:ℝ) := by exact_mod_cast prime.pos
  have qone : 1 ≤ (q:ℝ) := by exact_mod_cast prime.one_le
  have odd : Odd q := prime.odd_of_ne_two (by omega)
  calc
    _ ≤ (q:ℝ)^(-(ε/2)+(a-t)) := Real.rpow_le_rpow_of_exponent_le qone (by unfold a t; linarith)
    _ = (q:ℝ)^(-(ε/2))*(q:ℝ)^(a-t) := Real.rpow_add qpos _ _
    _ ≤ f ⟨p,hp⟩ * (q:ℝ)^(a-t) := mul_le_mul_of_nonneg_right (coeff.le.trans (hmin _)) (Real.rpow_nonneg qpos.le _)
    _ ≤ _ := hb ⟨p,hp⟩ q odd res

/-- For dimensions at least two the same lower estimate gives the asserted Nikodym set. -/
theorem prime_asymptotic_nikodym (k : ℕ) (hk : 0 < k) (fixed : FixedTupleLower k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      ∃ N : Set (Point (ZMod q) (k+1)), IsNikodym N ∧
        (N.ncard:ℝ) ≤ (q:ℝ)^(k+1) - (q:ℝ)^((k:ℝ)+1-(1/2:ℝ)^k-ε) := by
  obtain ⟨Q,hQ,matching⟩ := prime_asymptotic_lower k (fun _ ↦ fixed) ε hε
  refine ⟨Q,hQ,?_⟩
  intro q prime hq
  have bound := nikodym_of_productIM_lower (K:=ZMod q) (show 2 ≤ k+1 by omega) _
    (Real.rpow_pos_of_pos (by exact_mod_cast prime.out.pos) _) (matching q hq)
  simpa only [ZMod.card] using bound

end Nikodym
