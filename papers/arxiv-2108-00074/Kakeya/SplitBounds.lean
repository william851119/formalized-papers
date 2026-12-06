import Kakeya.ConstraintSplit
import Kakeya.CountPolynomial

/-! Separate quotient bounds in equations (4) and (5) of Lemma 10. -/

namespace Kakeya
open MvPolynomial Filter Asymptotics
open scoped Topology
noncomputable section

variable {F : Type*} [Field F] {s : ℕ}

theorem low_codimension {q r R : ℕ} (hr : 0<r) (hR : r≤R)
    (p : Fin (s+1) → F) (B : Finset (Fin s → F)) :
    Module.finrank F (Poly (Fin (s+1)) F ⧸ (conditions p B (lowIndices s q r R)).ker) ≤
      (R+s).choose (s+1) := by
  let L : Poly (Fin (s+1)) F →ₗ[F] (↥(boundedExponents (s+1) (R-1)) → F) :=
    LinearMap.pi (fun a ↦ (aeval p).toLinearMap.comp (hasse a.val))
  have sub : L.ker ≤ (conditions p B (lowIndices s q r R)).ker := by
    intro f hf
    have van : Vanishes R p f := by
      intro a ha
      exact congrFun (LinearMap.mem_ker.mp hf) ⟨a,mem_boundedExponents.mpr (by omega)⟩
    apply LinearMap.mem_ker.mpr
    funext e
    exact low_lineCoefficient p e.1.val e.2.val.1 e.2.val.2 R
      ((mem_lowIndices hr ..).mp e.2.property).2.2 f van
  haveI : Module.Finite F (Poly (Fin (s+1)) F ⧸ L.ker) := Module.Finite.equiv L.quotKerEquivRange.symm
  have le := LinearMap.finrank_range_le (Submodule.factor sub)
  rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective sub),finrank_top] at le
  apply le.trans
  rw [L.quotKerEquivRange.finrank_eq]
  apply (Submodule.finrank_le L.range).trans_eq
  simp [card_boundedExponents,show R-1+(s+1)=R+s by omega]

theorem high_codimension (q r R : ℕ) (p : Fin (s+1) → F) (B : Finset (Fin s → F)) :
    Module.finrank F (Poly (Fin (s+1)) F ⧸ (conditions p B (highIndices s q r R)).ker) ≤
      B.card*(highIndices s q r R).card := by
  let H := conditions p B (highIndices s q r R)
  rw [H.quotKerEquivRange.finrank_eq]
  exact (Submodule.finrank_le H.range).trans_eq (by simp)

theorem low_count_asymptotic (s q : ℕ) (hq : 2≤q) :
    (fun k : ℕ => ((((2*q-1)*k+s).choose (s+1)):ℝ) - (((2-1/(q:ℝ))*((q:ℝ)*k))^(s+1)/(s+1).factorial)) =O[atTop]
      (fun k : ℕ => ((q:ℝ)*k)^s) := by
  have comp : (fun k : ℕ => (k:ℝ)^s) =O[atTop] (fun k : ℕ => ((q:ℝ)*k)^s) := by
    apply IsBigO.of_bound'
    exact Eventually.of_forall (fun k => by
      simp only [Real.norm_eq_abs,abs_of_nonneg (show 0≤(k:ℝ)^s by positivity),
        abs_of_nonneg (show 0≤((q:ℝ)*k)^s by positivity)]
      have qr : (1:ℝ)<q := by exact_mod_cast (show 1<q by omega)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith) _)
  have h := choose_bigO (2*q-1) (s+1) (by omega : 0<2*q-1)
  have cb : ((2*q-1:ℕ):ℝ) = (2-1/(q:ℝ))*q := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    have qn : (q:ℝ) ≠ 0 := by exact_mod_cast (show q≠0 by omega)
    field_simp
  apply (h.trans comp).congr' _ (Eventually.of_forall (fun _ => rfl))
  exact Eventually.of_forall (fun k => by
    dsimp only
    rw [show (2*q-1)*k+(s+1)-1=(2*q-1)*k+s by omega,cb]
    simp only [mul_pow]
    ring)

end
end Kakeya
