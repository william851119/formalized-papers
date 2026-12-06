import Kakeya.PointRank
import Kakeya.HighAsymptotic

/-! The uniform error term in Lemma 10 for the actual pointwise quotient. -/

namespace Kakeya
open Filter Asymptotics
open scoped Topology
noncomputable section

/-- In dimension s+1, the error constant and the starting multiplicity in
Lemma 10 are uniform over the center and its incident directions. -/
theorem local_codimension_asymptotic (F : Type*) [Field F] [Fintype F] (s : ℕ) :
    let q := Fintype.card F
    ∃ C : ℝ, 0≤C ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ (p : Fin (s+1) → F) (B : Finset (Fin s → F)),
      let r := q*k
      (Module.finrank F (Poly (Fin (s+1)) F ⧸ pointSpace q r ((2*q-1)*k) p B) : ℝ) ≤
        ((2-1/(q:ℝ))^(s+1)+B.card*s*(1-1/(q:ℝ)))*(r:ℝ)^(s+1)/(s+1).factorial + C*(r:ℝ)^s := by
  let q := Fintype.card F
  let b := 2*q-1
  have hq : 2≤q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hb : 0<b := by dsimp [b]; omega
  obtain ⟨A,hA,alo⟩ := isBigO_iff'.mp (choose_bigO b (s+1) hb)
  obtain ⟨D,hD,ahi⟩ := isBigO_iff'.mp (high_count_asymptotic s q hq)
  obtain ⟨N, bounds⟩ := eventually_atTop.mp ((alo.and ahi).and (eventually_ge_atTop 1))
  refine ⟨A+(q:ℝ)^s*D, by positivity, N, ?_⟩
  intro k hk p B
  obtain ⟨⟨lo,hi⟩,hpos⟩ := bounds k hk
  have qpos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have rank := point_codimension (q:=q) (r:=q*k) (R:=b*k) (Nat.mul_pos (by omega) hpos)
    (Nat.mul_le_mul_right k (by dsimp [b]; omega)) p B
  have rank' : (Module.finrank F (_ ⧸ pointSpace q (q*k) (b*k) p B):ℝ) ≤
      ((b*k+s).choose (s+1):ℝ) + (B.card:ℝ)*(highIndices s q (q*k) (b*k)).card := by exact_mod_cast rank
  have bm : b*k+(s+1)-1 = b*k+s := by omega
  change ‖((b*k+(s+1)-1).choose (s+1):ℝ) - _ * (k:ℝ)^(s+1)‖ ≤ A*‖(k:ℝ)^s‖ at lo
  change ‖((highIndices s q (q*k) (b*k)).card:ℝ) - _ * (k:ℝ)^(s+1)‖ ≤ D*‖(k:ℝ)^s‖ at hi
  simp only [bm,Real.norm_eq_abs,abs_of_nonneg (show 0≤(k:ℝ)^s by positivity)] at lo hi
  have highLead := high_leading_coefficient s q (by omega)
  rw [highLead] at hi
  have lowBound := (le_abs_self _).trans lo
  have highBound := (le_abs_self _).trans hi
  have card : (B.card:ℝ) ≤ (q:ℝ)^s := by exact_mod_cast (show B.card≤q^s by simpa [q] using B.card_le_univ)
  have cB := mul_le_mul_of_nonneg_left highBound (Nat.cast_nonneg B.card)
  have extra := mul_le_mul_of_nonneg_right card (show 0≤D*(k:ℝ)^s by positivity)
  have err : (A+(q:ℝ)^s*D)*(k:ℝ)^s ≤ (A+(q:ℝ)^s*D)*((q*k:ℕ):ℝ)^s := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast Nat.pow_le_pow_left (show k ≤ q*k by simpa using Nat.mul_le_mul_right k (by omega : 1≤q)) s
  have cb : (b:ℝ) = (2-1/(q:ℝ))*q := by
    dsimp [b]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp
  rw [cb,mul_pow] at lowBound
  change (Module.finrank F (_ ⧸ pointSpace q (q*k) (b*k) p B):ℝ) ≤
    ((2-1/(q:ℝ))^(s+1)+B.card*s*(1-1/(q:ℝ)))*((q*k:ℕ):ℝ)^(s+1)/(s+1).factorial +
      (A+(q:ℝ)^s*D)*((q*k:ℕ):ℝ)^s
  refine le_trans ?_ (add_le_add le_rfl err)
  push_cast
  rw [mul_pow]
  have l := sub_le_iff_le_add.mp lowBound
  have h := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp highBound) (Nat.cast_nonneg B.card)
  refine rank'.trans ((add_le_add l h).trans ?_)
  rw [mul_add]
  calc
    _ ≤ _ := add_le_add le_rfl (add_le_add extra le_rfl)
    _ = _ := by ring

end
end Kakeya
