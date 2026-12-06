import Spread.LocalLimits
import Spread.JointVanishing
import Mathlib.Data.Nat.Cast.Order.Field

namespace Spread
open Kakeya MvPolynomial
open scoped Classical Topology
noncomputable section
variable {F : Type*} [Field F] {s : ℕ}

def realPointSpace (γ n : ℕ) (v : ℝ) (p : Fin (s+1) → F) (B : Finset (Fin s → F)) :
    Submodule F (Poly (Fin (s+1)) F) :=
  ⨅ (b : ↥B) (i : Exponent s) (_ : i.degree<n) (j : ℕ) (_ : (j:ℝ)<v-i.degree/(γ:ℝ)),
    (lineCoefficient p b.val i j).ker

theorem mem_realPointSpace (γ n : ℕ) (v : ℝ) (p : Fin (s+1) → F) (B : Finset (Fin s → F))
    (f : Poly (Fin (s+1)) F) :
    f ∈ realPointSpace γ n v p B ↔ ∀ b ∈ B, ∀ i : Exponent s, i.degree<n → ∀ j : ℕ,
      (j:ℝ)<v-i.degree/(γ:ℝ) → lineCoefficient p b i j f=0 := by
  simp [realPointSpace, Submodule.mem_iInf,LinearMap.mem_ker]

theorem jointOrder_iff_coefficients (γ n : ℕ) (v : ℝ) (a b : Fin s → F) (t : F)
    (f : Poly (Fin (s+1)) F) :
    JointOrder n v γ a b t f ↔ ∀ i : Exponent s, i.degree<n → ∀ j : ℕ,
      (j:ℝ)<v-i.degree/(γ:ℝ) →
      lineCoefficient (linePoint (Fin.cons 0 a) (Fin.cons 1 b) t) b i j f=0 := by
  simp only [JointOrder,Polynomial.X_sub_C_pow_dvd_iff,Polynomial.X_pow_dvd_iff,
    Nat.lt_ceil,centered_restriction,lineCoefficient_apply]

theorem rounded_pointSpace_le (γ n : ℕ) (v : ℝ) (p : Fin (s+1) → F) (B : Finset (Fin s → F)) :
    pointSpace γ n ⌈v⌉₊ p B ≤ realPointSpace γ n v p B := by
  intro f hf
  apply (mem_realPointSpace ..).mpr
  intro b hb i hi j hj
  apply (mem_pointSpace ..).mp hf b hb i hi j
  have h : ((j+i.degree/γ:ℕ):ℝ)<v := by
    rw [Nat.cast_add]
    linarith [Nat.cast_div_le (α:=ℝ) (m:=i.degree) (n:=γ)]
  have := Nat.lt_ceil.mpr h
  omega

instance finite_pointQuotient (γ n R : ℕ) (p : Fin (s+1) → F) (B : Finset (Fin s → F)) :
    Module.Finite F (Poly (Fin (s+1)) F ⧸ pointSpace γ n R p B) := by
  let L := conditions p B (Spread.highIndices s γ n 0 R)
  have sub : L.ker ≤ pointSpace γ n R p B := by
    intro f h
    apply (mem_pointSpace ..).mpr
    intro b hb i hi j hj
    exact congrFun (LinearMap.mem_ker.mp h)
      (⟨b,hb⟩,⟨(i,j),(Spread.mem_highIndices ..).mpr ⟨hi,hj,Nat.zero_le _⟩⟩)
  haveI : Module.Finite F (Poly (Fin (s+1)) F ⧸ L.ker) := Module.Finite.equiv L.quotKerEquivRange.symm
  exact Module.Finite.of_surjective (Submodule.factor sub) (Submodule.factor_surjective sub)

instance finite_realPointQuotient (γ n : ℕ) (v : ℝ) (p : Fin (s+1) → F) (B : Finset (Fin s → F)) :
    Module.Finite F (Poly (Fin (s+1)) F ⧸ realPointSpace γ n v p B) :=
  Module.Finite.of_surjective (Submodule.factor (rounded_pointSpace_le γ n v p B))
    (Submodule.factor_surjective _)

theorem real_codimension_bound (γ n : ℕ) {u c : ℝ} (hu : 0<u) (hn : 0<n)
    (p : Fin (s+1) → F) (B : Finset (Fin s → F)) :
    Module.finrank F (Poly (Fin (s+1)) F ⧸ realPointSpace γ n (c*n) p B) ≤
      localCount s γ B.card u c n := by
  have sub := rounded_pointSpace_le γ n (c*n) p B
  have le := LinearMap.finrank_range_le (Submodule.factor sub)
  rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective sub),finrank_top] at le
  exact le.trans (point_codimension_bound (U:=threshold u n) (Nat.ceil_pos.mpr
    (mul_pos hu (by exact_mod_cast hn))) p B)

/-- Claim 4.6 for the exact real height, with an arbitrarily small additive error
after normalization. This also covers zero limiting coefficients. -/
theorem point_codimension_asymptotic (γ : ℕ) (hγ : 0<γ) {u c : ℝ} (hu : 1≤u) (huc : u≤c)
    (p : Fin (s+1) → F) (B : Finset (Fin s → F)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (Module.finrank F (Poly (Fin (s+1)) F ⧸
      realPointSpace γ n (c*n) p B):ℝ)/(n:ℝ)^(s+1) < localVolume s γ B.card u c + ε := by
  have lim := local_count_limit s γ B.card hγ hu huc
  filter_upwards [Filter.eventually_ge_atTop 1,lim.eventually_lt_const (lt_add_of_pos_right _ hε)] with n hn h
  have rank := real_codimension_bound (u:=u) (c:=c) γ n (by linarith) hn p B
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr rank) (by positivity)) h

end
end Spread
