import AffineStats.Fourier
import AffineStats.Monotonicity
import Mathlib.Algebra.Order.BigOperators.Expect

/-! The choice of a restriction and the hyperplane pairs in §3. -/

open Module
open scoped BigOperators Classical

namespace AffineStats

/-- Some restriction has local bad density at most the global bad density. -/
theorem exists_good_restriction {n m d : ℕ} (hd : d ≤ m) (hm : m ≤ n)
    (A : Set (Space n)) (s : ℕ) : ∃ W : Flat (Space n) m,
    1 - flatDensity d s (chartMap W ⁻¹' A) ≤ 1 - flatDensity d s A := by
  classical
  letI := Fintype.ofFinite (Flat (Space n) m)
  letI := nonempty_flat hm
  let f (W : Flat (Space n) m) := flatDensity d s (chartMap W ⁻¹' A)
  obtain ⟨W, _, hW⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Flat (Space n) m)).Nonempty) f
  refine ⟨W, sub_le_sub_left ?_ 1⟩
  rw [flatDensity_eq_average_restrictions hd hm]
  have h : (𝔼 H : Flat (Space n) m, f H) ≤ f W :=
    Finset.expect_le Finset.univ_nonempty (fun H _ => hW ▸ Finset.le_sup' (f := f) (Finset.mem_univ H))
  simpa only [Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card, f] using h

private abbrev F₂ := ZMod 2
variable {V : Type*} [AddCommGroup V] [Module F₂ V] [Finite V]

abbrev Frequency (V : Type*) [AddCommGroup V] [Module F₂ V] := {ξ : Dual F₂ V // ξ ≠ 0}

private noncomputable def levelFlat {d : ℕ} (dim : finrank F₂ V = d+1)
    (ξ : Frequency V) (b : F₂) : Flat V d := by
  let x := Classical.choose (LinearMap.surjective ξ.property b)
  refine ⟨AffineSubspace.mk' x (LinearMap.ker ξ.val), AffineSubspace.mk'_nonempty _ _, ?_⟩
  rw [AffineSubspace.direction_mk']
  exact Nat.succ.inj ((Dual.finrank_ker_add_one_of_ne_zero ξ.property).trans dim)

private theorem mem_levelFlat {d : ℕ} (dim : finrank F₂ V = d+1)
    (ξ : Frequency V) (b : F₂) (y : V) : y ∈ (levelFlat dim ξ b).val ↔ ξ.val y = b := by
  change ξ.val (y - Classical.choose (LinearMap.surjective ξ.property b)) = 0 ↔ _
  rw [map_sub, Classical.choose_spec (LinearMap.surjective ξ.property b), sub_eq_zero]

omit [Finite V] in
private theorem ker_injective {ξ ψ : Dual F₂ V} (h : LinearMap.ker ξ = LinearMap.ker ψ) : ξ = ψ := by
  ext x
  have hz : ξ x = 0 ↔ ψ x = 0 := by change x ∈ LinearMap.ker ξ ↔ x ∈ LinearMap.ker ψ; rw [h]
  rcases (by decide : ∀ b : F₂, b = 0 ∨ b = 1) (ξ x) with ha | ha
  · exact ha.trans (hz.mp ha).symm
  · rcases (by decide : ∀ b : F₂, b = 0 ∨ b = 1) (ψ x) with hb | hb
    · exact False.elim (zero_ne_one ((hz.mpr hb).symm.trans ha))
    · exact ha.trans hb.symm

/-- Every affine hyperplane over the binary field has exactly one nonzero
normal functional and one level in the binary field. -/
noncomputable def hyperplaneParameters {d : ℕ} (dim : finrank F₂ V = d+1) :
    Frequency V × F₂ ≃ Flat V d := by
  apply Equiv.ofBijective (fun p => levelFlat dim p.1 p.2)
  constructor
  · rintro ⟨ξ,b⟩ ⟨ψ,c⟩ he
    have dir := congrArg (fun F : Flat V d => F.val.direction) he
    have eq : ξ = ψ := Subtype.ext (ker_injective (by simpa [levelFlat] using dir))
    subst ψ
    obtain ⟨x,hx⟩ := LinearMap.surjective ξ.property b
    have hy := (mem_levelFlat dim ξ b x).mpr hx
    change levelFlat dim ξ b = levelFlat dim ξ c at he
    rw [he] at hy
    exact Prod.ext rfl (hx.symm.trans ((mem_levelFlat dim ξ c x).mp hy))
  · intro H
    let U := H.val.direction
    have hd := Submodule.finrank_quotient_add_finrank U
    change finrank F₂ (V ⧸ U) + finrank F₂ U = finrank F₂ V at hd
    have hU : finrank F₂ U = d := H.property.2
    let e : (V ⧸ U) ≃ₗ[F₂] F₂ := LinearEquiv.ofFinrankEq _ _
      (by rw [finrank_self]; omega)
    let ξ := e.toLinearMap.comp U.mkQ
    have hsur : Function.Surjective ξ := e.surjective.comp U.mkQ_surjective
    have hn : ξ ≠ 0 := by
      obtain ⟨x,hx⟩ := hsur 1
      intro he
      simp [he] at hx
    obtain ⟨x,hx⟩ := H.property.1
    let normal : Frequency V := ⟨ξ,hn⟩
    refine ⟨⟨normal,ξ x⟩, Subtype.ext ?_⟩
    apply AffineSubspace.ext_of_direction_eq
    · change (AffineSubspace.mk' _ (LinearMap.ker ξ)).direction = U
      simp [ξ, LinearMap.ker_comp, e.ker]
    · exact ⟨x, (mem_levelFlat dim normal _ x).mpr rfl, hx⟩

theorem mem_hyperplaneParameters {d : ℕ} (dim : finrank F₂ V = d+1) (p : Frequency V × F₂) (x : V) :
    x ∈ (hyperplaneParameters dim p).val ↔ p.1.val x = p.2 :=
  mem_levelFlat dim p.1 p.2 x

private instance : Finite (Dual F₂ V) :=
  Finite.of_injective _ (DFunLike.coe_injective (F := V →ₗ[F₂] F₂))

private def level (S : Set V) (ξ : Dual F₂ V) (b : F₂) := S ∩ {x | ξ x = b}

private theorem level_partition (S : Set V) (ξ : Dual F₂ V) :
    (level S ξ 0).ncard + (level S ξ 1).ncard = S.ncard := by
  have sep : Disjoint (level S ξ 0) (level S ξ 1) :=
    Set.disjoint_left.mpr (fun _ h0 h1 => zero_ne_one (h0.2.symm.trans h1.2))
  have cover : level S ξ 0 ∪ level S ξ 1 = S := by
    ext x
    rcases (by decide : ∀ b : F₂, b = 0 ∨ b = 1) (ξ x) with h | h <;> simp [level, h]
  rw [← Set.ncard_union_eq sep, cover]

private theorem level_card {d : ℕ} (dim : finrank F₂ V = d+1) (S : Set V) (p : Frequency V × F₂) :
    (((hyperplaneParameters dim p).val : Set V) ∩ S).ncard = (level S p.1.val p.2).ncard := by
  congr 1
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_hyperplaneParameters, level, Set.mem_setOf_eq]
  exact and_comm

/-- The two binary level counts give the real, unnormalized Fourier coefficient. -/
theorem fourier_eq_level_difference (S : Set V) (ξ : Dual F₂ V) :
    indicatorFourier S ξ = ((S ∩ {x | ξ x = 0}).ncard : ℝ) - (S ∩ {x | ξ x = 1}).ncard := by
  classical
  letI := Fintype.ofFinite V
  have sumLevel (b : F₂) : (∑ x : V, if x ∈ level S ξ b then (1:ℝ) else 0) = (level S ξ b).ncard := by
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
    congr 2
    ext x
    simp
  change fourier _ ξ = ((level S ξ 0).ncard : ℝ) - (level S ξ 1).ncard
  rw [← sumLevel, ← sumLevel, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases (by decide : ∀ b : F₂, b = 0 ∨ b = 1) (ξ x) with h | h <;>
    by_cases hx : x ∈ S <;> simp [Set.indicator, level, binarySign, h, hx]

private theorem frequency_card {d : ℕ} (dim : finrank F₂ V = d+1) :
    Nat.card (Frequency V) + 1 = 2^(d+1) := by
  let D : Set (Dual F₂ V) := Set.univ
  have sub := Set.ncard_diff_singleton_add_one (a := (0 : Dual F₂ V)) (s := D) (Set.mem_univ _)
  have count : Nat.card (Dual F₂ V) = 2^(d+1) := by
    rw [Module.natCard_eq_pow_finrank (K := F₂), Subspace.dual_finrank_eq, dim]
    simp [Nat.card_eq_fintype_card, ZMod.card, F₂]
  have co : Nat.card (Frequency V) = (D \ {0}).ncard :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun x : Dual F₂ V => by simp [D]))
  rw [co, sub, ← count, Set.ncard_univ]

private abbrev good {d : ℕ} (_dim : finrank F₂ V = d+1) (s : ℕ) (S : Set V) :=
  {p : Frequency V × F₂ // (level S p.1.val p.2).ncard = s}

private theorem density_levels {d : ℕ} (dim : finrank F₂ V = d+1) (s : ℕ) (S : Set V) :
    flatDensity d s S = (Nat.card (good dim s S) : ℝ) / (Nat.card (Frequency V) * 2) := by
  let e := hyperplaneParameters dim
  let iso := e.subtypeEquiv (p := fun p => (level S p.1.val p.2).ncard = s)
    (q := fun H => ((H.val : Set V) ∩ S).ncard = s)
    (fun p => (congrArg (· = s) (level_card dim S p)).symm.to_iff)
  rw [flatDensity, ← Nat.card_congr iso, ← Nat.card_congr e, Nat.card_prod]
  rw [show Nat.card F₂ = 2 from (Nat.card_eq_fintype_card.trans (ZMod.card 2)), Nat.cast_mul, Nat.cast_ofNat]

/-- When the two levels cannot both be good, at most one hyperplane per
nonzero frequency is good. -/
theorem balanced_of_density {d s : ℕ} (dim : finrank F₂ V = d+1) (S : Set V)
    (dense : 1/2 < flatDensity d s S) : S.ncard = 2*s := by
  by_contra h
  have inj : Function.Injective (fun p : good dim s S => p.val.1) := by
    rintro ⟨⟨ξ,b⟩, hb⟩ ⟨⟨ψ,c⟩, hc⟩ eq
    change ξ = ψ at eq
    subst ψ
    apply Subtype.ext
    change (ξ,b) = (ξ,c)
    congr 1
    have part := level_partition S ξ.val
    change (level S ξ.val b).ncard = s at hb
    change (level S ξ.val c).ncard = s at hc
    rcases (by decide : ∀ b : F₂, b = 0 ∨ b = 1) b with rfl | rfl <;>
      rcases (by decide : ∀ b : F₂, b = 0 ∨ b = 1) c with rfl | rfl <;> first | rfl | exfalso; omega
  have bound := Nat.card_le_card_of_injective _ inj
  rw [density_levels dim] at dense
  have pos : 0 < Nat.card (Frequency V) := by
    have := frequency_card dim
    have hpow : 1 < 2^(d+1) := Nat.one_lt_pow (by omega) (by decide)
    omega
  have lt := (lt_div_iff₀ (by positivity)).mp dense
  have hreal : (Nat.card (good dim s S) : ℝ) ≤ Nat.card (Frequency V) := by exact_mod_cast bound
  linarith

private theorem good_iff_vanishes {s : ℕ} (S : Set V) (bal : S.ncard = 2*s)
    (ξ : Dual F₂ V) (b : F₂) : (level S ξ b).ncard = s ↔ indicatorFourier S ξ = 0 := by
  have part := (level_partition S ξ).trans bal
  have diff := fourier_eq_level_difference S ξ
  change indicatorFourier S ξ = ((level S ξ 0).ncard : ℝ) - (level S ξ 1).ncard at diff
  rw [diff, sub_eq_zero, Nat.cast_inj]
  rcases (by decide : ∀ b : F₂, b = 0 ∨ b = 1) b with rfl | rfl <;> omega

/-- For a balanced restriction, the bad fraction is the proportion of
nonzero frequencies in its Fourier support. -/
theorem local_bad_density {d s : ℕ} (dim : finrank F₂ V = d+1) (S : Set V)
    (hs : S.Nonempty) (bal : S.ncard = 2*s) :
    1 - flatDensity d s S =
      ((fourierSupport S).ncard - 1 : ℝ) / ((2:ℝ)^(d+1)-1) := by
  classical
  let T := fourierSupport S
  have hzero : (0 : Dual F₂ V) ∈ T := by
    change indicatorFourier S 0 ≠ 0
    rw [indicatorFourier_zero]
    exact_mod_cast hs.ncard_pos.ne'
  let iso : ((Tᶜ : Set (Dual F₂ V)) × F₂) ≃ good dim s S :=
    { toFun := fun ⟨ξ,b⟩ =>
        ⟨(⟨ξ.val, fun he => ξ.property (he ▸ hzero)⟩,b),
          (good_iff_vanishes S bal ξ.val b).mpr (not_ne_iff.mp ξ.property)⟩
      invFun := fun p =>
        (⟨p.val.1.val, not_ne_iff.mpr ((good_iff_vanishes S bal _ _).mp p.property)⟩, p.val.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have goodCard : Nat.card (good dim s S) = Tᶜ.ncard * 2 := by
    rw [← Nat.card_congr iso, Nat.card_prod]
    rw [show Nat.card F₂ = 2 from (Nat.card_eq_fintype_card.trans (ZMod.card 2))]
    rfl
  have allCard : Nat.card (Dual F₂ V) = 2^(d+1) := by
    rw [Module.natCard_eq_pow_finrank (K := F₂), Subspace.dual_finrank_eq, dim]
    rw [show Nat.card F₂ = 2 from (Nat.card_eq_fintype_card.trans (ZMod.card 2))]
  have part := T.ncard_add_ncard_compl
  rw [allCard] at part
  have normal := frequency_card dim
  have hfreq : (Nat.card (Frequency V) : ℝ) + 1 = (2:ℝ)^(d+1) := by exact_mod_cast normal
  have hpart : (T.ncard : ℝ) + Tᶜ.ncard = (2:ℝ)^(d+1) := by exact_mod_cast part
  have hpos : (1:ℝ) < 2^(d+1) := one_lt_pow₀ (by norm_num) (by omega)
  have hne : (Nat.card (Frequency V) : ℝ) ≠ 0 := by linarith
  rw [density_levels dim, goodCard, Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_right _ _ (by norm_num : (2:ℝ) ≠ 0)]
  change 1 - (Tᶜ.ncard : ℝ) / Nat.card (Frequency V) = (T.ncard - 1 : ℝ) / _
  rw [show (2:ℝ)^(d+1)-1 = Nat.card (Frequency V) by linarith]
  field_simp
  linarith

/-- The low local bad density gives the two-sided integer bounds on the
actual support of the restricted indicator, for every admissible odd j. -/
theorem restricted_support_bounds {d k j : ℕ} (dim : finrank F₂ V = d+1) (S : Set V)
    (odd : Odd j) (hkd : k ≤ d) (hk : 1 ≤ k)
    (rare : 1 - flatDensity d (j*2^k) S < (1/2:ℝ)^k) :
    S.ncard = j*2^(k+1) ∧ (0 : Dual F₂ V) ∈ fourierSupport S ∧
    2^(d-k) ≤ (fourierSupport S).ncard ∧ (fourierSupport S).ncard ≤ 2^(d+1-k) := by
  have hhalf : (1/2:ℝ)^k ≤ 1/2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk
  have bal := balanced_of_density dim S (s := j*2^k) (by linarith)
  have cardS : S.ncard = j*2^(k+1) := by rw [bal, pow_succ]; ring
  have hj : j ≠ 0 := by obtain ⟨t,ht⟩ := odd; omega
  have pos : 0 < S.ncard := by rw [cardS]; positivity
  have hs := Set.nonempty_of_ncard_ne_zero pos.ne'
  have hzero : (0 : Dual F₂ V) ∈ fourierSupport S := by
    change indicatorFourier S 0 ≠ 0
    rw [indicatorFourier_zero]
    exact_mod_cast pos.ne'
  have lower := fourier_support_lower S hs
  have val : padicValNat 2 S.ncard = k+1 := by
    have nd : ¬2 ∣ j := by obtain ⟨t,ht⟩ := odd; omega
    rw [cardS, ← Nat.factorization_def _ Nat.prime_two, Nat.factorization_mul hj (by positivity),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd nd, Nat.factorization_pow_self Nat.prime_two, zero_add]
  rw [dim, val, Nat.add_sub_add_right] at lower
  refine ⟨cardS, hzero, lower, ?_⟩
  rw [local_bad_density dim S hs bal, div_pow, one_pow] at rare
  have hpow : (1:ℝ) < 2^(d+1) := one_lt_pow₀ (by norm_num) (by omega)
  have mult := (div_lt_div_iff₀ (by linarith) (by positivity)).mp rare
  by_contra! large
  have cast : ((2:ℝ)^(d+1-k))+1 ≤ (fourierSupport S).ncard := by exact_mod_cast large
  have prod : (2:ℝ)^(d+1-k) * 2^k = 2^(d+1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have le := mul_le_mul_of_nonneg_right (show (2:ℝ)^(d+1-k) ≤ (fourierSupport S).ncard - 1 by linarith) (by positivity : (0:ℝ) ≤ 2^k)
  linarith

end AffineStats
