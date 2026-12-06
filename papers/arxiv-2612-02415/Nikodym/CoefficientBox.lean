import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! Coefficient boxes and conjugate bounds in §§3.2–3.3. -/

open Module Finset

namespace Nikodym

def coeffBox {ι R : Type*} [AddCommGroup R] (B : Basis ι ℤ R) (T : ℝ) : Set R :=
  {x | ∀ i, |(B.repr x i : ℝ)| ≤ T}

private theorem abs_cast_le (z : ℤ) (T : ℝ) :
    |(z:ℝ)| ≤ T ↔ z ∈ Finset.Icc (-⌊T⌋) ⌊T⌋ := by
  rw [Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨hl,hr⟩
    have h : -z ≤ ⌊T⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, Int.le_floor.mpr hr⟩
  · rintro ⟨hl,hr⟩
    have h := Int.le_floor.mp (show -z ≤ ⌊T⌋ by omega)
    push_cast at h
    exact ⟨by linarith, Int.le_floor.mp hr⟩

private noncomputable def boxEquiv {ι R : Type*} [Fintype ι] [AddCommGroup R]
    (B : Basis ι ℤ R) (T : ℝ) :
    coeffBox B T ≃ (ι → ↥(Finset.Icc (-⌊T⌋) ⌊T⌋)) where
  toFun x i := ⟨B.repr x.val i, (abs_cast_le _ _).mp (x.property i)⟩
  invFun f := ⟨B.equivFun.symm (fun i => (f i).val), fun i => by
    rw [← B.equivFun_apply, B.equivFun.apply_symm_apply]
    exact (abs_cast_le _ _).mpr (f i).property⟩
  left_inv x := Subtype.ext (B.equivFun.symm_apply_apply x.val)
  right_inv f := by
    ext i
    change B.repr (B.equivFun.symm (fun i => (f i).val)) i = (f i).val
    rw [← B.equivFun_apply, B.equivFun.apply_symm_apply]

theorem coeffBox_finite {ι R : Type*} [Fintype ι] [AddCommGroup R] (B : Basis ι ℤ R) (T : ℝ) :
    (coeffBox B T).Finite := by
  classical
  letI := Finite.of_equiv _ (boxEquiv B T).symm
  exact Set.toFinite _

/-- The exact number of lattice points, including a real, nonintegral box radius. -/
theorem card_coeffBox {ι R : Type*} [Fintype ι] [AddCommGroup R] (B : Basis ι ℤ R)
    (T : ℝ) (hT : 0 ≤ T) : (coeffBox B T).ncard = (2*⌊T⌋₊+1)^(Fintype.card ι) := by
  classical
  change Nat.card (coeffBox B T) = _
  rw [Nat.card_congr (boxEquiv B T), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_coe, Int.card_Icc]
  congr 1
  rw [← Int.floor_toNat]
  have hn := Int.floor_nonneg.mpr hT
  omega

/-- Every real conjugate is bounded by the sum of the absolute contributions
of the basis terms. The parameter P bounds each conjugate basis element. -/
theorem embedding_bound {ι R : Type*} [Fintype ι] [CommRing R] (B : Basis ι ℤ R)
    (σ : R →+* ℝ) (P T : ℝ) (hb : ∀ i, |σ (B i)| ≤ P)
    {x : R} (hx : x ∈ coeffBox B T) :
    |σ x| ≤ (Fintype.card ι : ℝ)*P*T := by
  calc
    |σ x| = |∑ i, (B.repr x i : ℝ)*σ (B i)| := by
      conv_lhs => rw [← B.sum_repr x, map_sum]
      simp [zsmul_eq_mul]
    _ ≤ ∑ i, |(B.repr x i : ℝ)*σ (B i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, T*P := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hx i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
    _ = _ := by simp [mul_assoc, mul_comm, mul_left_comm]

/-- Select a large level of an integer-valued observable on a finite set. -/
theorem large_integer_fiber {R : Type*} (S : Set R) (hs : S.Finite)
    (f : R → ℤ) (u v : ℤ) (huv : u ≤ v) (bounded : ∀ x ∈ S, u ≤ f x ∧ f x ≤ v) :
    ∃ c ∈ Finset.Icc u v, S.ncard ≤ (v+1-u).toNat * (S ∩ (f ⁻¹' {c})).ncard := by
  classical
  let s := hs.toFinset
  let t := Finset.Icc u v
  let count (c : ℤ) := (s.filter (fun x => f x = c)).card
  have ht : t.Nonempty := ⟨u, Finset.mem_Icc.mpr ⟨le_rfl,huv⟩⟩
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image t count ht
  refine ⟨c,hc,?_⟩
  have hsum : s.card = ∑ z ∈ t, count z :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_Icc.mpr (bounded x (by simpa [s] using hx)))
  have hcount : count c = (S ∩ (f ⁻¹' {c})).ncard := by
    have eq : (↑(s.filter (fun x => f x = c)) : Set R) = S ∩ f ⁻¹' {c} := by
      ext x
      simp [s]
    rw [← eq, Set.ncard_coe_finset]
  have box : s.card = S.ncard := (Set.ncard_eq_toFinset_card _ hs).symm
  rw [← box, hsum, ← Int.card_Icc, ← hcount]
  simpa [t] using (Finset.sum_le_sum (s := t) (g := fun _ => count c) (fun z hz => hmax z hz))

theorem coeffBox_large_fiber {ι R : Type*} [Fintype ι] [AddCommGroup R]
    (B : Basis ι ℤ R) (T : ℝ) (hT : 0 ≤ T) (f : R → ℤ) (u v : ℤ) (huv : u ≤ v)
    (bounded : ∀ x ∈ coeffBox B T, u ≤ f x ∧ f x ≤ v) :
    ∃ c ∈ Finset.Icc u v, (2*⌊T⌋₊+1)^(Fintype.card ι) ≤
      (v+1-u).toNat * ((coeffBox B T) ∩ (f ⁻¹' {c})).ncard := by
  rw [← card_coeffBox B T hT]
  exact large_integer_fiber _ (coeffBox_finite B T) f u v huv bounded

end Nikodym
