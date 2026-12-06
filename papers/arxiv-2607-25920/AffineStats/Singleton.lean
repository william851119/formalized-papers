import AffineStats.Cubes
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.LinearCombination

/-! Optimization of the singleton bound in §4. -/

namespace AffineStats

open scoped BigOperators
open Finset

section indicators

open scoped Classical
variable {V : Type*} [AddCommGroup V] [Fintype V] {d : ℕ}

/-- Probability that exactly one **label** of the random cube belongs to A. -/
noncomputable def singletonCubeProb (d : ℕ) (A : Set V) : ℝ :=
  𝔼 v : Fin d → V, 𝔼 x : V, if ∃! w : CubeLabel d, cubeVertex x v w ∈ A then 1 else 0

private noncomputable def matchLabel (w : CubeLabel d) (A : Set V) (p : CubeLabel d) (x : V) : ℝ :=
  if (x ∈ A ↔ p = w) then 1 else 0

private theorem singleton_ind (P : CubeLabel d → Prop) :
    (if ∃! w, P w then (1 : ℝ) else 0) =
      ∑ w, if (∀ p, P p ↔ p = w) then 1 else 0 := by
  classical
  by_cases h : ∃! w, P w
  · rw [if_pos h]
    obtain ⟨w, hw, huniq⟩ := h
    rw [Finset.sum_eq_single w]
    · rw [if_pos fun p => ⟨huniq p, fun e => e ▸ hw⟩]
    · intro y _ hy
      exact if_neg fun h => hy ((h w).mp hw).symm
    · simp
  · rw [if_neg h]
    symm
    exact Finset.sum_eq_zero fun w _ => if_neg fun hw => h ⟨w,(hw w).mpr rfl, fun p => (hw p).mp⟩

private theorem singletonCubeProb_sum (A : Set V) :
    singletonCubeProb d A = ∑ w : CubeLabel d, cubeAverage (matchLabel w A) := by
  unfold singletonCubeProb cubeAverage matchLabel
  simp only [Fintype.prod_boole]
  simp_rw [singleton_ind, Finset.expect_sum_comm]

private def labelFlip (a p : CubeLabel d) : CubeLabel d := fun i => (a i).xor (p i)

private theorem flip_flip (a p : CubeLabel d) : labelFlip a (labelFlip a p) = p := by
  ext i
  cases h : a i <;> cases hp : p i <;> simp [labelFlip,h,hp]

private theorem flip_self (a : CubeLabel d) : labelFlip a a = fun _ => false := by
  ext i; cases h : a i <;> simp [labelFlip,h]

private theorem flip_zero (a : CubeLabel d) : labelFlip a (fun _ => false) = a := by
  ext i; cases h : a i <;> simp [labelFlip,h]

omit [Fintype V] in
private theorem cubeVertex_flip [Module (ZMod 2) V] (x : V) (v : Fin d → V) (a p : CubeLabel d) :
    cubeVertex (cubeVertex x v a) v p = cubeVertex x v (labelFlip a p) := by
  have two (y : V) : y+y=0 := by
    calc y+y = ((1:ZMod 2)+1) • y := by simp [add_smul]
         _ = 0 := by rw [show (1:ZMod 2)+1=0 by decide, zero_smul]
  unfold cubeVertex
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : a j <;> cases hh : p j <;> simp [labelFlip, h, hh, two]

private theorem matchLabel_symmetric [Module (ZMod 2) V] (w : CubeLabel d) (A : Set V) :
    cubeAverage (matchLabel w A) = cubeAverage (matchLabel (d := d) (fun _ => false) A) := by
  classical
  unfold cubeAverage matchLabel
  simp only [Fintype.prod_boole]
  refine Finset.expect_congr rfl fun v _ => ?_
  apply Fintype.expect_equiv (Equiv.addRight (∑ i, if w i then v i else 0))
  intro x
  change (if ∀ p, cubeVertex x v p ∈ A ↔ p = w then (1:ℝ) else 0) =
    (if ∀ p, cubeVertex (cubeVertex x v w) v p ∈ A ↔ p = (fun _ => false) then 1 else 0)
  suffices e : (∀ p, cubeVertex x v p ∈ A ↔ p = w) ↔
      (∀ p, cubeVertex (cubeVertex x v w) v p ∈ A ↔ p = (fun _ => false)) by simp only [e]
  have inj : Function.Injective (labelFlip w) := Function.LeftInverse.injective (flip_flip w)
  constructor
  · intro h p
    rw [cubeVertex_flip, h]
    simpa only [flip_zero] using (inj.eq_iff (a := p) (b := fun _ => false))
  · intro h p
    have eq := h (labelFlip w p)
    rw [cubeVertex_flip, flip_flip] at eq
    exact eq.trans (by simpa only [flip_self] using (inj.eq_iff (a := p) (b := w)))

/-- Symmetry among the 2^d labels in §4, including degenerate cubes. -/
theorem singletonCubeProb_per_label [Module (ZMod 2) V] (A : Set V) (w : CubeLabel d) :
    singletonCubeProb d A / (2:ℝ)^d =
      cubeAverage (fun p x => if (x ∈ A ↔ p = w) then 1 else 0) := by
  rw [singletonCubeProb_sum]
  change (∑ p : CubeLabel d, cubeAverage (matchLabel p A)) / _ = cubeAverage (matchLabel w A)
  simp_rw [matchLabel_symmetric _ A]
  simp [CubeLabel]

private theorem product_complement (w : CubeLabel d) (z : CubeLabel d → ℝ) :
    (∏ p, if p=w then 1-z p else z p) =
      (∏ p, if p=w then 1 else z p) - ∏ p, z p := by
  classical
  have spec (a : ℝ) : (∏ p, if p=w then a else z p) =
      a * ∏ p : {p : CubeLabel d // p ≠ w}, z p := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun p => if p=w then a else z p) w]
    rw [if_pos rfl]
    apply congrArg (a * ·)
    exact Finset.prod_congr rfl fun p _ => if_neg p.property
  have point (p) : (if p=w then 1-z p else z p) = if p=w then 1-z w else z p := by
    by_cases e : p=w <;> simp [e]
  simp_rw [point]
  rw [spec, spec, Fintype.prod_eq_mul_prod_subtype_ne z w]
  ring

/-- The indicator input at the distinguished vertex is the complement of the
common input on the other vertices. Multilinearity gives a difference of cube averages. -/
theorem singleton_cube_difference [Module (ZMod 2) V] (A : Set V) (w : CubeLabel d) :
    let f : V → ℝ := fun x => if x ∈ A then 0 else 1
    singletonCubeProb d A / (2:ℝ)^d =
      cubeAverage (oneHole w f) - cubeAverage (fun (_ : CubeLabel d) => f) := by
  classical
  intro f
  rw [singletonCubeProb_per_label A w]
  unfold cubeAverage
  rw [← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro v _
  rw [← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro x _
  have h (p : CubeLabel d) :
      (if (cubeVertex x v p ∈ A ↔ p=w) then (1:ℝ) else 0) =
      (if p=w then 1-f (cubeVertex x v p) else f (cubeVertex x v p)) := by
    by_cases hp : p=w <;> by_cases hA : cubeVertex x v p ∈ A <;> simp_all [f]
  simpa only [h, oneHole] using product_complement w (fun p => f (cubeVertex x v p))

/-- The inequality p/2^d ≤ u^(2^d−1)(1−u) in the singleton proof,
where u is the Uᵈ quantity of the complement indicator. -/
theorem singleton_cube_estimate [Module (ZMod 2) V] (hd : 0 < d) (A : Set V) :
    let f : V → ℝ := fun x => if x ∈ A then 0 else 1
    let u := gowersNorm d f
    0 ≤ u ∧ u ≤ 1 ∧ singletonCubeProb d A / (2:ℝ)^d ≤ u^(2^d-1)*(1-u) := by
  classical
  intro f u
  let w : CubeLabel d := fun _ => false
  have hf x : 0 ≤ f x ∧ f x ≤ 1 := by dsimp [f]; split <;> norm_num
  let M := cubeAverage fun (_ : CubeLabel d) => f
  have hM : 0 ≤ M := cubeAverage_nonneg _ fun _ x => (hf x).1
  have h1 : M ≤ 1 := Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.expect_le Finset.univ_nonempty fun _ _ => Finset.prod_le_one (fun _ _ => (hf _).1) (fun _ _ => (hf _).2)
  have hu : u = M ^ (((2^d:ℕ):ℝ)⁻¹) := rfl
  have hpow : u^(2^d) = M := by
    rw [hu, Real.rpow_inv_natCast_pow hM (pow_ne_zero _ (by decide))]
  have h := gowers_one_hole hd w f (fun x => (hf x).1)
  change cubeAverage (oneHole w f) ≤ M ^ _ at h
  rw [div_eq_inv_mul, Real.rpow_mul_natCast hM, ← hu] at h
  have diff := singleton_cube_difference A w
  change singletonCubeProb d A / _ = cubeAverage (oneHole w f) - M at diff
  refine ⟨hu ▸ Real.rpow_nonneg hM _, hu ▸ Real.rpow_le_one hM h1 (by positivity), ?_⟩
  have hs : 2^d - 1 + 1 = 2^d := Nat.sub_add_cancel (Nat.one_le_two_pow)
  rw [← hpow, ← hs, pow_succ] at diff
  linarith only [diff, h]

end indicators

/-- The last scalar maximization on p. 7, with m denoting the number
of labels other than the distinguished label. -/
theorem singleton_scalar_max {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 ≤ u) :
    u^m * (1-u) ≤ ((m : ℝ) / (m+1))^m * (1 - (m : ℝ) / (m+1)) := by
  let v : ℝ := (m : ℝ) / (m+1)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv' : ((m : ℝ)+1) * v = m := by dsimp [v]; field_simp
  have ber := pow_add_mul_le_add_pow (a := u) (b := v-u) hu (by linarith) (m+1)
  rw [Nat.add_sub_cancel, Nat.cast_add_one, add_sub_cancel, pow_succ, pow_succ] at ber
  apply (mul_le_mul_iff_right₀ hm').mp
  change (m : ℝ)*(u^m*(1-u)) ≤ (m : ℝ)*(v^m*(1-v))
  calc
    _ = u^m*u + ((m:ℝ)+1)*u^m*(v-u) := by linear_combination -(u^m)*hv'
    _ ≤ v^m*v := ber
    _ = _ := by linear_combination (v^m)*hv'

/-- Display (10), the sharp upper bound for exactly one hit among the 2^d labels. -/
theorem labeled_singleton_upper {V : Type*} [AddCommGroup V] [Fintype V] [Module (ZMod 2) V]
    {d : ℕ} (hd : 0 < d) (A : Set V) :
    singletonCubeProb d A ≤ (1 - (1/2:ℝ)^d)^(2^d-1) := by
  classical
  obtain ⟨hu, _, bound⟩ := singleton_cube_estimate hd A
  let m := 2^d-1
  have hN : m+1 = 2^d := Nat.sub_add_cancel Nat.one_le_two_pow
  have hm : 0 < m := Nat.sub_pos_of_lt (Nat.one_lt_pow hd.ne' (by decide))
  have hs := bound.trans (singleton_scalar_max hm hu)
  have cast : (m:ℝ)+1=(2:ℝ)^d := by exact_mod_cast hN
  rw [← cast, div_le_iff₀ (by positivity)] at hs
  have fac : (1 - (m:ℝ)/(m+1))*((m:ℝ)+1)=1 := by field_simp; ring
  rw [mul_assoc, fac, mul_one] at hs
  convert hs using 1
  have reciprocal : (1/2:ℝ)^d = 1/((m:ℝ)+1) := by rw [cast, div_pow, one_pow]
  rw [reciprocal]
  congr 1
  field_simp
  ring

end AffineStats
