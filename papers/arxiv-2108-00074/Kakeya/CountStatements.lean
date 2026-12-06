import Kakeya.SplitBounds
import Kakeya.LatticeVolume
import Kakeya.SelectedLines

/-! The separate high-degree rank estimate and the dimension of the test space. -/

namespace Kakeya
open MeasureTheory Filter Asymptotics
open scoped Topology
noncomputable section

theorem high_codimension_asymptotic (F : Type*) [Field F] [Fintype F] (s : ℕ) :
    let q := Fintype.card F
    ∃ C : ℝ, 0≤C ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ (p : Fin (s+1) → F) (B : Finset (Fin s → F)),
      let r := q*k
      let S := highIndices s q r ((2*q-1)*k)
      (Module.finrank F (Poly (Fin (s+1)) F ⧸ (conditions p B S).ker):ℝ) ≤
        B.card * (volume (highPolytope s q)).toReal * (r:ℝ)^(s+1) + C*(r:ℝ)^s := by
  let q := Fintype.card F
  have hq : 2≤q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨D,hD,bd⟩ := isBigO_iff'.mp (high_lattice_volume_asymptotic s q hq)
  obtain ⟨N,ev⟩ := eventually_atTop.mp bd
  refine ⟨(q:ℝ)^s*D,by positivity,N,?_⟩
  intro k hk p B
  let r := q*k
  let S := highIndices s q r ((2*q-1)*k)
  have err := ev k hk
  have E : (S.card:ℝ) ≤ D*(r:ℝ)^s + (volume (highPolytope s q)).toReal*(r:ℝ)^(s+1) := by
    change ‖(S.card:ℝ)-_*((q:ℝ)*k)^(s+1)‖ ≤ D*‖((q:ℝ)*k)^s‖ at err
    rw [←Nat.cast_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0≤(r:ℝ)^s by positivity)] at err
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans err)
  have rank := high_codimension q r ((2*q-1)*k) p B
  have rank' : (Module.finrank F (Poly (Fin (s+1)) F ⧸ (conditions p B S).ker):ℝ) ≤ (B.card:ℝ)*S.card :=
    by exact_mod_cast rank
  have card : (B.card:ℝ) ≤ (q:ℝ)^s := by exact_mod_cast (show B.card≤q^s by simpa [q] using B.card_le_univ)
  have bound := mul_le_mul_of_nonneg_right card (show 0≤D*(r:ℝ)^s by positivity)
  change (Module.finrank F (Poly (Fin (s+1)) F ⧸ (conditions p B S).ker):ℝ) ≤
    B.card*(volume (highPolytope s q)).toReal*(r:ℝ)^(s+1)+(q:ℝ)^s*D*(r:ℝ)^s
  calc
    _ ≤ _ := rank'
    _ ≤ _ := mul_le_mul_of_nonneg_left E (Nat.cast_nonneg B.card)
    _ = (B.card:ℝ)*(D*(r:ℝ)^s) + B.card*((volume (highPolytope s q)).toReal*(r:ℝ)^(s+1)) := by ring
    _ ≤ (q:ℝ)^s*(D*(r:ℝ)^s) + B.card*((volume (highPolytope s q)).toReal*(r:ℝ)^(s+1)) :=
      add_le_add bound le_rfl
    _ = _ := by ring

theorem test_space_dimension (F : Type*) [Field F] (s q r : ℕ) (hq : 1≤q) (hr : 0<r) :
    Module.finrank F (testSpace F s q r) =
      (q-1)*r*(r*q+s-1).choose s + (r*q+s).choose (s+1) := by
  rw [testSpace_finrank,card_testIndices _ _ _ hq hr]

theorem test_space_dimension_asymptotic (F : Type*) [Field F] (s q : ℕ) (hq : 0<q) :
    (fun k : ℕ => (Module.finrank F (testSpace F s q (q*k)):ℝ) -
        ((1-1/(q:ℝ))/s.factorial+1/(s+1).factorial) * ((q:ℝ)*((q:ℝ)*k))^(s+1)) =O[atTop]
      (fun k : ℕ => ((q:ℝ)*k)^s) := by
  simp only [testSpace_finrank]
  have qr : 0<(q:ℝ) := by exact_mod_cast hq
  have comp : (fun k : ℕ => (k:ℝ)^s) =O[atTop] (fun k : ℕ => ((q:ℝ)*k)^s) := by
    apply IsBigO.of_bound'
    exact Eventually.of_forall (fun k => by
      simp only [Real.norm_eq_abs,abs_of_nonneg (show 0≤(k:ℝ)^s by positivity),
        abs_of_nonneg (show 0≤((q:ℝ)*k)^s by positivity)]
      have one : (1:ℝ) ≤ q := by exact_mod_cast hq
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith) _)
  have h := test_count_asymptotic s q hq
  rw [testCountPoly_coeff _ _ hq] at h
  apply (h.trans comp).congr' _ (Eventually.of_forall (fun _ => rfl))
  exact Eventually.of_forall (fun k => by
    dsimp only
    rw [Nat.cast_mul, Nat.cast_sub (by omega),Nat.cast_one]
    simp only [mul_pow,pow_succ]
    field_simp)

end
end Kakeya
