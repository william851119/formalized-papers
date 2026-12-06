import Spread.RealConditions
import Spread.Moment

namespace Spread
open Filter Kakeya
open scoped Topology
noncomputable section

theorem testVolume_coefficient {s : ℕ} (hs : 0<s) (L : ℕ) (v : ℝ) :
    testVolume s (lineRoot s L) v =
      -(s:ℝ)/(s+1).factorial * (L:ℝ)*lineRoot s L + v/s.factorial*L := by
  unfold testVolume
  rw [pow_succ,lineRoot_pow hs,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  ring

theorem localVolume_coefficient {s γ : ℕ} (hs : 0<s) (hγ : 0<γ) (m : ℕ) (c : ℝ) :
    localVolume s γ m (lineRoot s m) c =
      -(s:ℝ)/(s+1).factorial * m*(lineRoot s m-1) +
        m*(c/s.factorial-(1/(γ:ℝ))*s/(s+1).factorial) := by
  unfold localVolume highVolume
  rw [pow_succ,lineRoot_pow hs,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have gn : (γ:ℝ)≠0 := by exact_mod_cast hγ.ne'
  field_simp
  ring

/-- The leading coefficient stated in Claim 4.5, obtained after removing the
epsilon slack in the horizontal test degree. -/
theorem claim_four_five {s : ℕ} (hs : 0<s) (L : ℕ) (v : ℝ) :
    Tendsto (fun ε : ℝ => testVolume s ((1-ε)*lineRoot s L) v) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (-(s:ℝ)/(s+1).factorial * L*lineRoot s L + v/s.factorial*L)) := by
  rw [←testVolume_coefficient hs]
  have h : Continuous (fun ε : ℝ => testVolume s ((1-ε)*lineRoot s L) v) := by
    unfold testVolume
    fun_prop
  simpa using h.continuousAt.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto

/-- Claim 4.6 with m equal to the actual number of incident slopes; the
estimate concerns the full, real-threshold polynomial quotient at p. -/
theorem claim_four_six {F : Type*} [Field F] {s γ : ℕ} (hs : 0<s) (hγ : 0<γ)
    (p : Fin (s+1) → F) (B : Finset (Fin s → F)) (hm : 0<B.card) {c : ℝ}
    (hc : lineRoot s B.card ≤ c) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (Module.finrank F (Poly (Fin (s+1)) F ⧸ realPointSpace γ n (c*n) p B):ℝ)/
      (n:ℝ)^(s+1) < -(s:ℝ)/(s+1).factorial * B.card*(lineRoot s B.card-1) +
          B.card*(c/s.factorial-(1/(γ:ℝ))*s/(s+1).factorial) + ε := by
  rw [←localVolume_coefficient hs hγ]
  exact point_codimension_asymptotic γ hγ (one_le_lineRoot s hm) hc p B he

/-- Definition 4.2 with all three thresholds stated as real numbers. -/
def realJointOrder {F : Type*} [Field F] {s : ℕ} (u v γ : ℝ) (a b : Fin s → F) (t : F)
    (f : Poly (Fin (s+1)) F) : Prop := JointOrder ⌈u⌉₊ v γ a b t f

theorem realJointOrder_iff {F : Type*} [Field F] {s : ℕ} (u v γ : ℝ) (a b : Fin s → F) (t : F)
    (f : Poly (Fin (s+1)) F) :
    realJointOrder u v γ a b t f ↔ ∀ i : Exponent s, (i.degree:ℝ)<u →
      (Polynomial.X-Polynomial.C t)^⌈v-i.degree/γ⌉₊ ∣
        lineRestriction (Fin.cons 0 a) (Fin.cons 1 b) (hasse (i.cons 0) f) := by
  simp only [realJointOrder,JointOrder,Nat.lt_ceil]

end
end Spread
