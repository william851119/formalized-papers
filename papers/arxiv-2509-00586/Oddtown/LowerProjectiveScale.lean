import Oddtown.LowerProjectiveParameters

namespace Oddtown.ProjectiveBlock
open Finset
open scoped Classical
noncomputable section

variable {ℓ : ℕ} {i : ℓ.primeFactors}

theorem other_count (i : ℓ.primeFactors) : Fintype.card (Other i) = ℓ.primeFactors.card-1 := by
  simp [Other,Fintype.card_subtype_compl]

/-- Choose the largest projective dimension whose q-th power scale fits
under X. The order loses at most a factor q². -/
private theorem choose_dim (j : Other i) {X : ℝ} (positive : 0<X)
    (large : (q i j.1 : ℝ)^(ℓ.factorization j.1.val+2)≤X) :
    ∃ s : ℕ, ℓ.factorization j.1.val+2≤s ∧
      X/(q i j.1:ℝ)^2 ≤ Fintype.card (Projective.Point (FieldAt i j.1) s) ∧
      (Fintype.card (Projective.Point (FieldAt i j.1) s):ℝ) ≤ X ∧
      (2:ℝ)^s ≤ X := by
  let Q : ℝ := q i j.1
  have qlt : 1<Q := by dsimp [Q]; exact_mod_cast q_gt_one j.2
  let m := ℓ.factorization j.1.val+2
  let z := Real.logb Q X
  have minlog : (m:ℝ) ≤ z := (Real.le_logb_iff_rpow_le qlt positive).mpr (by
    simpa only [Real.rpow_natCast] using large)
  let s := ⌊z⌋₊
  have low : m≤s := Nat.le_floor minlog
  have zpos : 0≤z := (Nat.cast_nonneg m).trans minlog
  have small : Q^s ≤ X := by simpa only [Real.rpow_natCast] using
    (Real.le_logb_iff_rpow_le qlt positive).mp (Nat.floor_le zpos)
  have next : X<Q^(s+1) := by
    have h : z < (↑(s+1 : ℕ) : ℝ) := by simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one z
    simpa only [Real.rpow_natCast] using (Real.logb_lt_iff_lt_rpow qlt positive).mp h
  have sp : 0<s := by dsimp [m] at low; omega
  have qle : (2:ℝ)≤Q := by dsimp [Q]; exact_mod_cast (show 2≤q i j.1 from q_gt_one j.2)
  refine ⟨s,low,?_,?_,(pow_le_pow_left₀ (by norm_num) qle s).trans small⟩
  · have h : Q^(s-1) ≤ (Fintype.card (Projective.Point (FieldAt i j.1) s) : ℝ) := by
      dsimp [Q]; exact_mod_cast factor_order_ge j.2 sp
    apply le_trans _ h
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<Q))).mpr
    change X ≤ Q^(s-1)*Q^2
    rw [←pow_add,show s-1+2=s+1 by omega]
    exact next.le
  · exact (show (Fintype.card (Projective.Point (FieldAt i j.1) s):ℝ)≤Q^s by
      dsimp [Q]; exact_mod_cast factor_order_le j.2 s).trans small

private def threshold (i : ℓ.primeFactors) : ℕ :=
  2 + univ.sup (fun j : Other i => q i j.1^(ℓ.factorization j.1.val+2))

def ratio (i : ℓ.primeFactors) : ℝ := ∏ j : Other i, ((q i j.1:ℝ)^2)⁻¹

theorem ratio_pos (i : ℓ.primeFactors) : 0<ratio i := by
  apply prod_pos
  intro j _
  exact inv_pos.mpr (sq_pos_of_pos (by exact_mod_cast (q_gt_one j.2).le.trans_lt' Nat.zero_lt_one : (0:ℝ)<q i j.1))

def scaleThreshold (i : ℓ.primeFactors) : ℝ := (threshold i : ℝ)^(Fintype.card (Other i))

theorem scaleThreshold_ge_one (i : ℓ.primeFactors) : 1 ≤ scaleThreshold i := by
  apply one_le_pow₀
  exact_mod_cast (show 1≤threshold i by dsimp [threshold]; omega)

/-- Each factor has order between X/q² and X, with X the common
(ω−1)-st root of the prescribed scale. -/
theorem choose_dimensions (many : 2≤ℓ.primeFactors.card) {R : ℝ} (large : scaleThreshold i≤R) :
    ∃ dims : Other i→ℕ, (∀ j,ℓ.factorization j.1.val+2≤dims j) ∧
    (∀ j, R^(1/(Fintype.card (Other i):ℝ))/(q i j.1:ℝ)^2 ≤
      Fintype.card (Projective.Point (FieldAt i j.1) (dims j))) ∧
    (∀ j, (Fintype.card (Projective.Point (FieldAt i j.1) (dims j)):ℝ) ≤ R^(1/(Fintype.card (Other i):ℝ))) ∧
    ∀ j,(dims j:ℝ) ≤ log₂ R := by
  let m := Fintype.card (Other i)
  have mp : 0<m := by dsimp [m]; rw [other_count]; omega
  have mr : (0:ℝ)<m := by exact_mod_cast mp
  have r1 : 1≤R := (scaleThreshold_ge_one i).trans large
  let X := R^(1/(m:ℝ))
  have xp : 0<X := Real.rpow_pos_of_pos (by linarith) _
  have cutoff : (threshold i:ℝ) ≤ X := by
    dsimp [X]
    rw [one_div]
    exact (Real.le_rpow_inv_iff_of_pos (by positivity) (by linarith) mr).mpr
      (by simpa [scaleThreshold,m] using large)
  have cap : X≤R := by
    have h := Real.rpow_le_rpow_of_exponent_le r1 ((div_le_iff₀ mr).mpr (show (1:ℝ)≤1*m by
      have : (1:ℝ)≤m := by exact_mod_cast mp
      linarith))
    simpa [X] using h
  have exists_dim (j : Other i) := choose_dim j xp (show (q i j.1:ℝ)^(ℓ.factorization j.1.val+2)≤X from
    (show (q i j.1:ℝ)^(ℓ.factorization j.1.val+2)≤threshold i by
      exact_mod_cast (show q i j.1^(ℓ.factorization j.1.val+2) ≤ threshold i by
        have h := le_sup (f:=fun j : Other i => q i j.1^(ℓ.factorization j.1.val+2)) (mem_univ j)
        dsimp [threshold]; omega)).trans cutoff)
  choose dims hd lo hi sz using exists_dim
  refine ⟨dims,hd,lo,hi,fun j => ?_⟩
  apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by linarith : 0<R)).mpr
  simpa only [Real.rpow_natCast] using (sz j).trans cap

end
end Oddtown.ProjectiveBlock
