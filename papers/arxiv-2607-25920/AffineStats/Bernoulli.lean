import AffineStats.Monotonicity
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness

/-! The random-density construction in the introduction: independently mark
each ambient point with probability 1 / 2^d, and average over all d-flats. -/

open Finset
open scoped BigOperators Classical
namespace AffineStats

private theorem independent_average {V C : Type*} [Fintype V] [Fintype C] (f : V → C → ℝ) :
    (𝔼 c : V → C, ∏ y, f y (c y)) = ∏ y, (𝔼 z, f y z) := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
  congr 1
  simpa using Finset.sum_prod_piFinset (Finset.univ : Finset C) f

private noncomputable def pattern {V C : Type*} (S : Finset V) (z : C) (x y : V) (b : C) : ℝ :=
  if y ∈ S → (b = z ↔ y = x) then 1 else 0

private theorem singleton_patterns {V C : Type*} [Fintype V] (S : Finset V) (z : C) (c : V → C) :
    (if (S.filter (fun y => c y = z)).card = 1 then (1:ℝ) else 0) =
      ∑ x ∈ S, ∏ y, pattern S z x y (c y) := by
  classical
  simp only [pattern, Fintype.prod_boole]
  have singleton (x : V) (hx : x ∈ S) :
      (∀ y ∈ S, c y = z ↔ y = x) ↔ S.filter (fun y => c y = z) = {x} := by
    constructor
    · intro h
      ext y
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hy,hc⟩ => (h y hy).mp hc, fun he => he ▸ ⟨hx,(h x hx).mpr rfl⟩⟩
    · intro h y hy
      simpa [hy] using (Finset.ext_iff.mp h y)
  by_cases h : (S.filter (fun y => c y = z)).card = 1
  · rw [if_pos h]
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
    have hmem : x ∈ S := Finset.mem_of_mem_filter x (hx ▸ Finset.mem_singleton_self x)
    rw [Finset.sum_eq_single x]
    · exact (if_pos ((singleton x hmem).mpr hx)).symm
    · intro y hy hyx
      apply if_neg
      intro test
      exact hyx (Finset.singleton_injective ((singleton y hy).mp test |>.symm.trans hx))
    · simp [hmem]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    exact if_neg (fun test => h (Finset.card_eq_one.mpr ⟨x,(singleton x hx).mp test⟩))

private theorem average_pattern {V C : Type*} [Fintype V] [Fintype C] (S : Finset V)
    (z : C) {x : V} (hx : x ∈ S) :
    (𝔼 c : V → C, ∏ y, pattern S z x y (c y)) =
      (1 / Fintype.card C : ℝ) * (1 - 1 / Fintype.card C : ℝ)^(S.card-1) := by
  classical
  letI : Nonempty C := ⟨z⟩
  rw [independent_average]
  have avg (y : V) : (𝔼 b : C, pattern S z x y b) =
      if y ∈ S then (if y = x then (1 / Fintype.card C : ℝ) else 1 - 1 / Fintype.card C) else 1 := by
    by_cases hy : y ∈ S
    · by_cases he : y = x
      · subst y
        simp [pattern, hx]
      · simp only [pattern, hy, he, iff_false, true_implies, if_false, if_true, Fintype.expect_eq_sum_div_card]
        simp only [Finset.sum_boole]
        rw [show (univ.filter (fun b : C => ¬ b = z)) = univ.erase z by ext b; simp [and_comm]]
        rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨z⟩)]
        push_cast
        field_simp
    · simp [pattern, hy]
  simp_rw [avg]
  rw [Finset.prod_ite_mem, Finset.univ_inter, ← Finset.prod_erase_mul _ _ hx]
  have eraseprod : (∏ y ∈ S.erase x, if y = x then (1 / Fintype.card C : ℝ) else 1 - 1 / Fintype.card C) =
      ∏ _y ∈ S.erase x, (1 - 1 / Fintype.card C : ℝ) := by
    apply Finset.prod_congr rfl
    intro y hy
    simp [(Finset.mem_erase.mp hy).1]
  rw [eraseprod, Finset.prod_const, Finset.card_erase_of_mem hx, mul_comm]
  simp

/-- Each site is independently selected by a uniform coloring when its color is z. -/
theorem bernoulli_singleton_average {V C : Type*} [Fintype V] [Fintype C] (S : Finset V) (z : C) :
    (𝔼 c : V → C, if (S.filter (fun y => c y = z)).card = 1 then (1:ℝ) else 0) =
      S.card * (1 / Fintype.card C : ℝ) * (1 - 1 / Fintype.card C : ℝ)^(S.card-1) := by
  simp_rw [singleton_patterns S z, Finset.expect_sum_comm]
  calc
    _ = ∑ _x ∈ S, (1 / Fintype.card C : ℝ) * (1 - 1 / Fintype.card C : ℝ)^(S.card-1) :=
      Finset.sum_congr rfl (fun x hx => average_pattern S z hx)
    _ = _ := by simp [mul_assoc]

theorem ncard_flat {n d : ℕ} (F : Flat (Space n) d) : (F.val : Set (Space n)).ncard = 2^d := by
  letI : Nonempty F.val := F.property.1.to_subtype
  change Nat.card F.val = _
  rw [← Nat.card_congr (flatChart F).toEquiv]
  simp [Space, Nat.card_eq_fintype_card, ZMod.card]

private theorem density_as_average {n d : ℕ} (A : Set (Space n)) (s : ℕ)
    [Fintype (Flat (Space n) d)] :
    flatDensity d s A = 𝔼 F : Flat (Space n) d, if ((F.val : Set (Space n)) ∩ A).ncard = s then 1 else 0 := by
  classical
  simp [flatDensity, Fintype.expect_eq_sum_div_card, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

set_option maxHeartbeats 600000 in
/-- The expected singleton flat density when each point has independent marking
probability 2^{-d}, with no limiting approximation in the ambient dimension. -/
theorem bernoulli_flat_average {d n : ℕ} (hd : d ≤ n) :
    (𝔼 c : Space n → Space d, flatDensity d 1 {y | c y = 0}) =
      (1-(1/2:ℝ)^d)^(2^d-1) := by
  classical
  letI := Fintype.ofFinite (Flat (Space n) d)
  letI := nonempty_flat hd
  conv_lhs => enter [2,c]; rw [density_as_average]
  rw [Finset.expect_comm]
  trans (𝔼 _F : Flat (Space n) d, (1-(1/2:ℝ)^d)^(2^d-1))
  swap
  · exact Fintype.expect_const _
  apply Finset.expect_congr rfl
  intro F _
  let S := (F.val : Set (Space n)).toFinset
  have cardS : S.card = 2^d := by
    exact (Set.ncard_eq_toFinset_card' _).symm.trans (ncard_flat F)
  have inter (c : Space n → Space d) : ((F.val : Set (Space n)) ∩ {y | c y = 0}).ncard =
      (S.filter (fun y => c y = 0)).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext y
    simp [S]
  trans (𝔼 c : Space n → Space d, if (S.filter (fun y => c y = 0)).card = 1 then (1:ℝ) else 0)
  · apply Finset.expect_congr rfl
    intro c _
    rw [inter c]
  trans (S.card * (1 / Fintype.card (Space d) : ℝ) * (1 - 1 / Fintype.card (Space d) : ℝ)^(S.card-1))
  · refine Eq.trans (Finset.expect_congr ?_ (fun c _ => ?_)) (bernoulli_singleton_average S (0 : Space d))
    · ext c
      simp
    · congr 4
  rw [cardS]
  have colors : Fintype.card (Space d) = 2^d := by simp [Space, ZMod.card]
  rw [colors]
  push_cast
  simp

theorem lambdaFinite_singleton_lower {n d : ℕ} (hd : d ≤ n) :
    (1-(1/2:ℝ)^d)^(2^d-1) ≤ lambdaFinite n d 1 := by
  rw [← bernoulli_flat_average hd]
  exact Finset.expect_le Finset.univ_nonempty (fun c _ => flatDensity_le_lambdaFinite n d 1 {y | c y = 0})

/-- The lower bound in the introduction for Theorem 1.3. -/
theorem lambda_singleton_lower (d : ℕ) : (1-(1/2:ℝ)^d)^(2^d-1) ≤ lambda d 1 := by
  apply ge_of_tendsto (tendsto_lambdaFinite d 1)
  filter_upwards [Filter.eventually_ge_atTop d] with n hn
  exact lambdaFinite_singleton_lower hn

end AffineStats
