import AffineStats.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Labeled cubes sampled with independent uniform base point and increments in §4. -/

open scoped BigOperators
open Finset

namespace AffineStats

/-- Boolean coordinates label the vertices of the binary cube. -/
abbrev CubeLabel (d : ℕ) := Fin d → Bool

/-- The labeled vertex indexed by the coordinates set to true. -/
def cubeVertex {V : Type*} [AddCommMonoid V] {d : ℕ} (x : V) (v : Fin d → V)
    (ω : CubeLabel d) : V :=
  x + ∑ i, if ω i then v i else 0

/-- The paper's multilinear cube form. Each base point and each direction tuple
has uniform weight, including tuples with linearly dependent directions. -/
noncomputable def cubeAverage {V : Type*} [AddCommMonoid V] [Fintype V] {d : ℕ}
    (f : CubeLabel d → V → ℝ) : ℝ :=
  𝔼 v : (Fin d → V), 𝔼 x : V, ∏ ω : CubeLabel d, f ω (cubeVertex x v ω)

theorem cubeAverage_nonneg {V : Type*} [AddCommMonoid V] [Fintype V] {d : ℕ}
    (f : CubeLabel d → V → ℝ) (hf : ∀ ω x, 0 ≤ f ω x) : 0 ≤ cubeAverage f :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hf _ _

theorem cubeAverage_one {V : Type*} [AddCommMonoid V] [Fintype V] (d : ℕ) :
    cubeAverage (fun (_ : CubeLabel d) (_ : V) => (1 : ℝ)) = 1 := by
  simp [cubeAverage]

section reflection
variable {V : Type*} [AddCommGroup V] [Fintype V] {d : ℕ}

private abbrev Rest (i : Fin d) := {j : Fin d // j ≠ i}

private def insertCoord {α : Type*} (i : Fin d) (a : α) (p : Rest i → α) : Fin d → α :=
  (Equiv.funSplitAt i α).symm (a,p)

@[simp] private lemma insertCoord_self {α : Type*} (i : Fin d) (a : α) (p : Rest i → α) :
    insertCoord i a p i = a := by simp [insertCoord, Equiv.funSplitAt_symm_apply]

@[simp] private lemma insertCoord_other {α : Type*} (i : Fin d) (a : α) (p : Rest i → α)
    (j : Rest i) : insertCoord i a p j.val = p j := by
  simp [insertCoord, Equiv.funSplitAt_symm_apply, j.property]

private def faceProduct (f : CubeLabel d → V → ℝ) (i : Fin d) (b : Bool)
    (v : Rest i → V) (x : V) :=
  ∏ ω : Rest i → Bool, f (insertCoord i b ω) (x + ∑ j, if ω j then v j else 0)

omit [Fintype V] in
private theorem product_split (f : CubeLabel d → V → ℝ) (i : Fin d) (v : Rest i → V)
    (t x : V) :
    (∏ ω : CubeLabel d, f ω (cubeVertex x (insertCoord i t v) ω)) =
      faceProduct f i false v x * faceProduct f i true v (x+t) := by
  classical
  rw [← (Equiv.funSplitAt i Bool).symm.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [faceProduct]
  have vert (b : Bool) (ω : Rest i → Bool) :
      cubeVertex x (insertCoord i t v) (insertCoord i b ω) =
        (x + if b then t else 0) + ∑ j, if ω j then v j else 0 := by
    unfold cubeVertex
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp only [insertCoord_self, insertCoord_other, add_assoc]
  change (∏ ω : Rest i → Bool, f (insertCoord i true ω)
    (cubeVertex x (insertCoord i t v) (insertCoord i true ω))) *
    (∏ ω : Rest i → Bool, f (insertCoord i false ω)
      (cubeVertex x (insertCoord i t v) (insertCoord i false ω))) = _
  simp only [vert, Bool.false_eq_true, if_false, if_true, add_zero]
  exact mul_comm _ _

private lemma expect_uncurry {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 p : α × β, f p) = 𝔼 a : α, 𝔼 b : β, f (a,b) := by
  simpa using Finset.expect_product Finset.univ Finset.univ f

private theorem mean_translate (f : V → ℝ) (x : V) :
    (𝔼 t : V, f (x+t)) = 𝔼 y : V, f y :=
  Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

/-- Condition on the other increments. The two parallel faces then have
independent uniform base points. -/
private theorem cubeAverage_split (f : CubeLabel d → V → ℝ) (i : Fin d) :
    cubeAverage f = 𝔼 v : Rest i → V,
      (𝔼 x : V, faceProduct f i false v x) * (𝔼 y : V, faceProduct f i true v y) := by
  classical
  unfold cubeAverage
  let g (v : Fin d → V) := 𝔼 x : V, ∏ ω : CubeLabel d, f ω (cubeVertex x v ω)
  change (𝔼 v, g v) = _
  rw [show (𝔼 v, g v) = (𝔼 p : V × (Rest i → V), g (insertCoord i p.1 p.2)) from
    (Fintype.expect_equiv (Equiv.funSplitAt i V).symm _ g (fun _ => rfl)).symm]
  rw [expect_uncurry, Finset.expect_comm]
  refine Finset.expect_congr rfl fun v _ => ?_
  change (𝔼 t : V, 𝔼 x : V, ∏ ω : CubeLabel d, f ω (cubeVertex x (insertCoord i t v) ω)) = _
  simp_rw [product_split f i v]
  rw [Finset.expect_comm]
  simp_rw [← Finset.mul_expect, mean_translate]
  rw [← Finset.expect_mul]

private def reflect (f : CubeLabel d → V → ℝ) (i : Fin d) (b : Bool) :
    CubeLabel d → V → ℝ := fun ω => f (Function.update ω i b)

omit [Fintype V] in
private theorem face_reflect (f : CubeLabel d → V → ℝ) (i : Fin d) (b c : Bool)
    (v : Rest i → V) (x : V) :
    faceProduct (reflect f i b) i c v x = faceProduct f i b v x := by
  unfold faceProduct reflect
  refine Finset.prod_congr rfl fun ω _ => ?_
  have h : Function.update (insertCoord i c ω) i b = insertCoord i b ω := by
    ext j
    by_cases hj : j = i
    · subst j; simp
    · exact (Function.update_of_ne hj ..).trans (by simp [insertCoord, Equiv.funSplitAt_symm_apply, hj])
  rw [h]

private theorem cubeAverage_reflect (f : CubeLabel d → V → ℝ) (i : Fin d) :
    (cubeAverage f)^2 ≤ cubeAverage (reflect f i false) * cubeAverage (reflect f i true) := by
  rw [cubeAverage_split f i, cubeAverage_split (reflect f i false) i,
    cubeAverage_split (reflect f i true) i]
  simp only [face_reflect, ← sq]
  exact Finset.expect_mul_sq_le_sq_mul_sq Finset.univ _ _

private def freeze (S : Finset (Fin d)) (w p : CubeLabel d) : CubeLabel d :=
  fun i => if i ∈ S then w i else p i

private def boolFlip : Equiv.Perm Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private def flip (i : Fin d) : Equiv.Perm (CubeLabel d) :=
  Equiv.piCongrRight (fun j => if j = i then boolFlip else Equiv.refl Bool)

private lemma freeze_reflect (S : Finset (Fin d)) (w p : CubeLabel d) (i : Fin d)
    (hi : i ∉ S) (b : Bool) :
    freeze S w (Function.update p i b) =
      freeze (insert i S) (Function.update w i b) p := by
  ext j
  by_cases h : j = i
  · subst j; simp [freeze, hi]
  · simp [freeze, h]

private noncomputable def mixedProduct (f : CubeLabel d → V → ℝ) (S : Finset (Fin d)) :=
  ∏ w : CubeLabel d, |cubeAverage fun p => f (freeze S w p)|

private theorem mixedProduct_step (f : CubeLabel d → V → ℝ) (S : Finset (Fin d))
    (i : Fin d) (hi : i ∉ S) : mixedProduct f S ≤ mixedProduct f (insert i S) := by
  classical
  let g (w : CubeLabel d) := |cubeAverage fun p => f (freeze (insert i S) w p)|
  have step (w : CubeLabel d) :
      |cubeAverage (fun p => f (freeze S w p))| ^ 2 ≤ g w * g (flip i w) := by
    have bound := cubeAverage_reflect (fun p => f (freeze S w p)) i
    apply le_trans (by simpa only [sq_abs] using bound)
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    have update (b : Bool) : Function.update w i b =
        if b = w i then w else flip i w := by
      ext j
      by_cases h : j = i
      · subst j
        cases hh : w i <;> cases b <;> simp [hh, flip, boolFlip, Equiv.piCongrRight_apply]
      · by_cases eq : b = w i <;> simp [h, eq, flip, Equiv.piCongrRight_apply]
    have refl_eq (b : Bool) : reflect (fun p => f (freeze S w p)) i b =
        fun p => f (freeze (insert i S) (if b = w i then w else flip i w) p) := by
      funext p
      simp only [reflect, freeze_reflect S w p i hi b, update]
    rw [refl_eq, refl_eq]
    cases w i <;> simp [g, mul_comm]
  have prodle := Finset.prod_le_prod (s := Finset.univ)
    (fun w _ => sq_nonneg |cubeAverage (fun p => f (freeze S w p))|) (fun w _ => step w)
  rw [Finset.prod_pow, Finset.prod_mul_distrib, Equiv.prod_comp (flip i) g, ← sq] at prodle
  exact (sq_le_sq₀ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _)).mp prodle

/-- Multilinear Gowers–Cauchy–Schwarz after raising to 2^d. Each uniformly
sampled increment is reflected once by the ordinary Cauchy–Schwarz inequality. -/
theorem gowers_cs_power (f : CubeLabel d → V → ℝ) :
    |cubeAverage f| ^ (2^d) ≤
      ∏ w : CubeLabel d, |cubeAverage fun (_ : CubeLabel d) => f w| := by
  classical
  have mono (S : Finset (Fin d)) : mixedProduct f ∅ ≤ mixedProduct f S := by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert i S hi ih => exact ih.trans (mixedProduct_step f S i hi)
  have h0 (w p : CubeLabel d) : freeze ∅ w p = p := by ext; simp [freeze]
  have hu (w p : CubeLabel d) : freeze Finset.univ w p = w := by ext; simp [freeze]
  simpa [mixedProduct, h0, hu, CubeLabel] using mono Finset.univ

end reflection

/-- The diagonal cube average raised to the reciprocal of the number of labels. -/
noncomputable def gowersNorm {V : Type*} [AddCommGroup V] [Fintype V] (d : ℕ) (f : V → ℝ) : ℝ :=
  (cubeAverage fun (_ : CubeLabel d) => f) ^ (((2^d : ℕ) : ℝ)⁻¹)

theorem diagonal_nonneg {V : Type*} [AddCommGroup V] [Fintype V] {d : ℕ} (hd : 0 < d)
    (f : V → ℝ) : 0 ≤ cubeAverage (fun (_ : CubeLabel d) => f) := by
  rw [cubeAverage_split _ (⟨0,hd⟩ : Fin d)]
  exact Finset.expect_nonneg fun _ _ => mul_self_nonneg _

/-- The general Gowers–Cauchy–Schwarz inequality used to prove Lemma 4.1. -/
theorem gowers_cs {V : Type*} [AddCommGroup V] [Fintype V] {d : ℕ} (hd : 0 < d)
    (f : CubeLabel d → V → ℝ) :
    |cubeAverage f| ≤ ∏ w : CubeLabel d, gowersNorm d (f w) := by
  let n := 2^d
  have hn : n ≠ 0 := pow_ne_zero _ (by decide)
  have power := gowers_cs_power f
  have root := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) n) power
    (show (0:ℝ) ≤ ((n:ℝ)⁻¹) by positivity)
  rw [Real.pow_rpow_inv_natCast (abs_nonneg _) hn, ← Real.finset_prod_rpow _ _ (fun _ _ => abs_nonneg _)] at root
  simpa only [abs_of_nonneg (diagonal_nonneg hd _), gowersNorm, n] using root

/-- At a distinguished label, replace the common input by the constant function one. -/
def oneHole {V : Type*} {d : ℕ} (w : CubeLabel d) (f : V → ℝ) (p : CubeLabel d) (x : V) : ℝ :=
  if p = w then 1 else f x

/-- Lemma 4.1, formulated for any choice of the constant-one position. -/
theorem gowers_one_hole {V : Type*} [AddCommGroup V] [Fintype V] {d : ℕ} (hd : 0 < d)
    (w : CubeLabel d) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    cubeAverage (oneHole w f) ≤
      (cubeAverage fun (_ : CubeLabel d) => f) ^ (((2^d-1 : ℕ) : ℝ) / ((2^d : ℕ) : ℝ)) := by
  classical
  have bound := (le_abs_self _).trans (gowers_cs hd (oneHole w f))
  have hfun (p : CubeLabel d) : oneHole w f p = if p = w then (fun _ => 1) else f := by
    funext x; by_cases h : p = w <;> simp [oneHole,h]
  have hcard : Fintype.card {p : CubeLabel d // p ≠ w} = 2^d-1 := by
    rw [Fintype.card_subtype_compl (fun p : CubeLabel d => p = w)]
    simp [CubeLabel]
  have normval (p : CubeLabel d) :
      gowersNorm d (oneHole w f p) = if p = w then 1 else gowersNorm d f := by
    rw [hfun]
    by_cases h : p = w
    · simp [h, gowersNorm, cubeAverage_one]
    · simp [h]
  have prodval :
      (∏ p : CubeLabel d, gowersNorm d (oneHole w f p)) = (gowersNorm d f)^(2^d-1) := by
    calc
      _ = gowersNorm d (oneHole w f w) *
          ∏ p : {j : CubeLabel d // j ≠ w}, gowersNorm d (oneHole w f p.val) :=
        Fintype.prod_eq_mul_prod_subtype_ne _ w
      _ = 1 * ∏ _p : {j : CubeLabel d // j ≠ w}, gowersNorm d f := by
        apply congrArg₂ (fun a b : ℝ => a*b)
        · exact (normval w).trans (if_pos rfl)
        · apply Finset.prod_congr rfl
          intro p _
          exact (normval p.val).trans (if_neg p.property)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, hcard, one_mul]
  rw [prodval, gowersNorm, ← Real.rpow_mul_natCast (cubeAverage_nonneg _ (fun _ => hf))] at bound
  simpa only [div_eq_inv_mul] using bound

end AffineStats
