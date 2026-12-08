import TightJoints.Curves.Basic
import Kakeya.IndexCounts

namespace TightJoints.Curves

open Module Finset MvPolynomial
noncomputable section
variable {d : ℕ} {K : Type*} [Field K]

/-- Proposition 2.5, the exact coefficient when two Hasse derivatives
are composed. It is valid in positive characteristic. -/
theorem hasse_comp (a b : Fin d →₀ ℕ) (f : Ambient d K) :
    Kakeya.hasse a (Kakeya.hasse b f) =
      (∏ i, (((a i + b i).choose (b i) : ℕ) : K)) • Kakeya.hasse (a+b) f := by
  classical
  conv => lhs; rw [f.as_sum, map_sum, map_sum]
  conv => rhs; rw [f.as_sum, map_sum, Finset.smul_sum]
  apply sum_congr rfl
  intro v _
  rw [Kakeya.hasse_monomial_index, Kakeya.hasse_monomial_index, Kakeya.hasse_monomial_index,
    MvPolynomial.smul_monomial]
  have sub : v-b-a = v-(a+b) := by ext i; simp; omega
  rw [sub]
  congr 1
  have factors (i : Fin d) : (v i).choose (b i) * (v i - b i).choose (a i) =
      (v i).choose (a i + b i) * (a i + b i).choose (b i) := by
    simpa using (Nat.choose_mul (n := v i) (k := a i+b i) (s := b i) (by omega)).symm
  have eq : (∏ i, ((v i).choose (b i) : K)) * (∏ i, (((v i-b i).choose (a i)) : K)) =
      (∏ i, ((v i).choose (a i+b i) : K)) * ∏ i, (((a i+b i).choose (b i)) : K) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => by
      rw [← Nat.cast_mul, ← Nat.cast_mul, factors i])
  simp only [Finsupp.tsub_apply, Finsupp.coe_add, Pi.add_apply, smul_eq_mul]
  rw [mul_assoc, eq]
  ring

theorem hasse_commutes (a b : Fin d →₀ ℕ) :
    Commute (Kakeya.hasse a : Module.End K (Ambient d K)) (Kakeya.hasse b) := by
  apply LinearMap.ext
  intro f
  change Kakeya.hasse a (Kakeya.hasse b f) = Kakeya.hasse b (Kakeya.hasse a f)
  rw [hasse_comp, hasse_comp, add_comm b a]
  congr 1
  exact prod_congr rfl (fun i _ => by rw [Nat.add_comm (b i) (a i), Nat.choose_symm_add])

/-- A constant-coefficient Hasse differential operator of bounded order. -/
def operators (d : ℕ) (K : Type*) [Field K] (r : ℕ) : Submodule K (Module.End K (Ambient d K)) :=
  Submodule.span K {D | ∃ a : Fin d →₀ ℕ, a.degree ≤ r ∧ D = Kakeya.hasse a}

theorem hasse_mem {a : Fin d →₀ ℕ} {n : ℕ} (le : a.degree ≤ n) :
    Kakeya.hasse a ∈ operators d K n := Submodule.subset_span ⟨a, le, rfl⟩

theorem operators_mul {a b : ℕ} {D E : Module.End K (Ambient d K)}
    (hD : D ∈ operators d K a) (hE : E ∈ operators d K b) : D*E ∈ operators d K (a+b) := by
  induction hD using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    induction hE using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, ht, rfl⟩ := hy
      have eq : (Kakeya.hasse s * Kakeya.hasse t : Module.End K (Ambient d K)) =
          (∏ i, (((s i+t i).choose (t i) : ℕ) : K)) • Kakeya.hasse (s+t) :=
        LinearMap.ext (fun f => hasse_comp s t f)
      rw [eq]
      exact (operators ..).smul_mem _ (hasse_mem (by rw [map_add]; omega))
    | zero => simp
    | add x y _ _ hx hy => simpa only [mul_add] using (operators ..).add_mem hx hy
    | smul c x _ hx => simpa only [mul_smul_comm] using (operators ..).smul_mem c hx
  | zero => simp
  | add x y _ _ hx hy => simpa only [add_mul] using (operators ..).add_mem hx hy
  | smul c x _ hx => simpa only [smul_mul_assoc] using (operators ..).smul_mem c hx

theorem operators_commute {a b : ℕ} {D E : Module.End K (Ambient d K)}
    (hD : D ∈ operators d K a) (hE : E ∈ operators d K b) : Commute D E := by
  induction hD using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, _, rfl⟩ := hx
    induction hE using Submodule.span_induction with
    | mem y hy => obtain ⟨t, _, rfl⟩ := hy; exact hasse_commutes s t
    | zero => exact Commute.zero_right _
    | add _ _ _ _ hx hy => exact hx.add_right hy
    | smul c _ _ hx => exact hx.smul_right c
  | zero => exact Commute.zero_left _
  | add _ _ _ _ hx hy => exact hx.add_left hy
  | smul c _ _ hx => exact hx.smul_left c

theorem Curve.operator_vanishes (C : Curve d K) {n m : ℕ} {D : Module.End K (Ambient d K)}
    (order : D ∈ operators d K n) (lt : n<m) {f : Ambient d K}
    (vanishes : C.VanishesAlong m f) : D f ∈ C.ideal := by
  induction order using Submodule.span_induction with
  | mem x hx => obtain ⟨a, le, rfl⟩ := hx; exact vanishes a (le.trans_lt lt)
  | zero => exact C.ideal.zero_mem
  | add _ _ _ _ hx hy => exact C.ideal.add_mem hx hy
  | smul c _ _ hx => exact (C.ideal.restrictScalars K).smul_mem c hx

end
end TightJoints.Curves
