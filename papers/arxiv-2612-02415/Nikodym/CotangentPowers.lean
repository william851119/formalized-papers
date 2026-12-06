import Nikodym.MonomialDimension
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Lifting a cotangent basis through successive powers of the point ideal. -/
namespace Nikodym
noncomputable section
open MvPolynomial
variable {E A : Type*} [Field E] [CommRing A] [Algebra E A] {r : ℕ}

private def coordinateSpan (y : Fin r → A) (k : ℕ) : Submodule E A :=
  (restrictTotalDegree (Fin r) E k).map (aeval y).toLinearMap

private theorem coordinateSpan_mono (y : Fin r → A) {n m : ℕ} (h : n ≤ m) :
    coordinateSpan (E := E) y n ≤ coordinateSpan y m := by
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨f,(mem_restrictTotalDegree ..).mpr (((mem_restrictTotalDegree ..).mp hf).trans h),rfl⟩

private theorem powers_in_span (y : Fin r → A) (k : ℕ) :
    (Submodule.span E (Set.range y))^k ≤ coordinateSpan y k := by
  induction k with
  | zero =>
    rw [pow_zero,Submodule.one_le]
    exact ⟨1,(mem_restrictTotalDegree ..).mpr (by simp),map_one (aeval (R := E) y)⟩
  | succ k ih =>
    rw [pow_succ]
    have linear : Submodule.span E (Set.range y) ≤ coordinateSpan y 1 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨X i,(mem_restrictTotalDegree ..).mpr (by simp),aeval_X ..⟩
    apply (mul_le_mul' ih linear).trans
    apply Submodule.mul_le.mpr
    rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
    exact ⟨f*g,(mem_restrictTotalDegree ..).mpr ((totalDegree_mul f g).trans
      (Nat.add_le_add ((mem_restrictTotalDegree ..).mp hf) ((mem_restrictTotalDegree ..).mp hg))),map_mul (aeval (R := E) y) _ _⟩

private theorem filtered_powers {U M : Submodule E A} (sub : U ≤ M) (first : M ≤ U ⊔ M^2) (k : ℕ) :
    M^k ≤ U^k ⊔ M^(k+1) := by
  induction k with
  | zero => simpa only [pow_zero] using (le_sup_left : (1 : Submodule E A) ≤ 1 ⊔ M^(0+1))
  | succ k ih =>
    calc
      M^(k+1) = M^k*M := pow_succ _ _
      _ ≤ (U^k ⊔ M^(k+1))*M := mul_le_mul_left ih _
      _ = U^k*M ⊔ M^((k+1)+1) := by rw [Submodule.sup_mul,pow_succ M (k+1)]
      _ ≤ (U^k*U ⊔ U^k*M^2) ⊔ M^((k+1)+1) := by
        apply sup_le_sup_right
        rw [← Submodule.mul_sup]
        exact mul_le_mul_right first _
      _ ≤ U^(k+1) ⊔ M^((k+1)+1) := by
        apply sup_le _ le_sup_right
        apply sup_le (by rw [pow_succ]; exact le_sup_left)
        apply le_trans (mul_le_mul_left (pow_le_pow_left' sub k) _)
        rw [← pow_add]
        exact le_sup_right

private theorem lift_cotangent_basis (m : Ideal A)
    (regular : Module.rank E m.Cotangent = r) :
    ∃ y : Fin r → A, (∀ i, y i ∈ m) ∧
      m.restrictScalars E ≤ Submodule.span E (Set.range y) ⊔ (m.restrictScalars E)^2 := by
  classical
  haveI : Module.Finite E m.Cotangent := Module.finite_of_rank_eq_nat regular
  let b := Module.finBasisOfFinrankEq E m.Cotangent (Module.finrank_eq_of_rank_eq regular)
  choose y hy using fun i : Fin r => m.toCotangent_surjective (b i)
  refine ⟨fun i => (y i : A),fun i => (y i).property,?_⟩
  intro a ha
  let x : m := ⟨a,ha⟩
  let w := m.toCotangent x
  let v : m := ∑ i : Fin r, (b.repr w i) • y i
  have he : m.toCotangent v = w := by
    change (m.toCotangent.restrictScalars E) v = w
    simp only [v, map_sum, map_smul, LinearMap.restrictScalars_apply, hy, b.sum_repr]
  have inh : a-(v:A) ∈ m^2 := m.toCotangent_eq.mp he.symm
  rw [← Submodule.restrictScalars_pow (by decide : (2:ℕ) ≠ 0)]
  apply Submodule.mem_sup.mpr
  refine ⟨v,?_,a-v,inh,by simp⟩
  change (∑ i : Fin r, (b.repr w i) • y i : m).val ∈ _
  simp only [AddSubmonoidClass.coe_finset_sum]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem polynomial_jet_representatives (z : A →ₐ[E] E)
    (regular : Module.rank E (RingHom.ker z).Cotangent = r) :
    ∃ y : Fin r → A, ∀ k : ℕ, ∀ a : A, ∃ f : GridPolynomial E r,
      f.totalDegree ≤ k ∧ a - aeval y f ∈ (RingHom.ker z)^(k+1) := by
  let m := RingHom.ker z
  let M := m.restrictScalars E
  obtain ⟨y,hy,hb⟩ := lift_cotangent_basis m regular
  let U := Submodule.span E (Set.range y)
  have incl : U ≤ M := Submodule.span_le.mpr (Set.range_subset_iff.mpr hy)
  refine ⟨y,?_⟩
  intro k
  have all (a : A) : a ∈ coordinateSpan y k ⊔ M^(k+1) := by
    induction k with
    | zero =>
      let c := z a
      have ker : a - algebraMap E A c ∈ m := by simp [m,RingHom.mem_ker,c]
      rw [zero_add,pow_one]
      exact Submodule.mem_sup.mpr ⟨algebraMap E A c,⟨C c,(mem_restrictTotalDegree ..).mpr (by simp),aeval_C ..⟩,
        a-algebraMap E A c,ker,by simp⟩
    | succ k ih =>
      apply (sup_le (le_trans (coordinateSpan_mono y (Nat.le_succ k)) le_sup_left)
        ((filtered_powers incl hb (k+1)).trans (sup_le (le_trans (powers_in_span y (k+1)) le_sup_left)
          le_sup_right))) ih
  intro a
  obtain ⟨_,⟨f,df,rfl⟩,h,hh,hs⟩ := Submodule.mem_sup.mp (all a)
  refine ⟨f,(mem_restrictTotalDegree ..).mp df,?_⟩
  change a - (aeval (R := E) y).toLinearMap f ∈ m^(k+1)
  rw [← hs, add_sub_cancel_left]
  change h ∈ (m^(k+1)).restrictScalars E
  rw [Submodule.restrictScalars_pow (Nat.succ_ne_zero k)]
  exact hh

end
end Nikodym
