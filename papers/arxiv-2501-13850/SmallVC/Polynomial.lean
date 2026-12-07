import SmallVC.PolynomialEstimate
import SmallVC.PolynomialAsymptotic
import SmallVC.PolynomialStar

namespace SmallVC
open Finset Polynomial
open scoped Classical
noncomputable section

/-- The quantitative deficit in the independent polynomial proof of Theorem 4.1. -/
theorem polynomial_deficit {d n : ℕ} (hd : 4≤d) (large : polynomialStart d≤n)
    {F : Finset (Finset (Fin n))} (uni : Uniform F (d+1)) (vc : F.vcDim≤d) :
    n^(d-4) ≤ polynomialConstant d * (n.choose d-F.card) := by
  have lo : d+3≤n := by unfold polynomialStart at large; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2≤n by omega)
  have pos : 1≤Fintype.card (Fin (k+2)) := by simp
  obtain ⟨E,D,H,eu,red,faces,heavy,rows⟩ := remnant_bounds hd (threshold d) uni vc pos
  simp only [Fintype.card_fin] at red heavy rows
  have fp := franklPach uni ((vcDim_le_iff uni).mp vc)
  rw [Fintype.card_fin] at fp
  have sub : F⊆layer (Fin (k+2)) (d+1) := fun A af => mem_layer.mpr (uni A af)
  have total := card_le_card sub
  rw [layer_card,Fintype.card_fin] at total
  have q : k+2-(d+1)=k+1-d := by omega
  rw [q] at rows
  have wide := layer_growth hd large
  simp only [Nat.add_sub_cancel] at wide
  have gr : 2*(k+1).choose (d-1)≤k.choose d := by simpa using wide
  have endgame := deficit_estimate hd (by omega) E eu fp total red faces rows gr
  exact absorb_errors hd large (by omega : k+1-d≤k+2) heavy (by simpa using endgame)

/-- Theorem 4.1. For fixed d ≥ 4 and all sufficiently large n, the
polynomial method improves the Frankl–Pach bound by Ω_d(n^(d−4)). -/
theorem theorem4_1 {d : ℕ} (hd : 4≤d) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n≥N, ∀ F : Finset (Finset (Fin n)),
      Uniform F (d+1) → F.vcDim≤d →
      (F.card:ℝ) ≤ (n.choose d:ℝ)-c*(n:ℝ)^(d-4) := by
  have cpos : 0<(polynomialConstant d:ℝ) := by exact_mod_cast polynomialConstant_pos d
  refine ⟨(polynomialConstant d:ℝ)⁻¹,inv_pos.mpr cpos,polynomialStart d,?_⟩
  intro n hn F uni vc
  have e := polynomial_deficit hd hn uni vc
  have fp := franklPach uni ((vcDim_le_iff uni).mp vc)
  rw [Fintype.card_fin] at fp
  have bound : (n:ℝ)^(d-4) ≤ (polynomialConstant d:ℝ)*((n.choose d:ℝ)-(F.card:ℝ)) := by
    rw [←Nat.cast_sub fp]
    exact_mod_cast e
  have h := (div_le_iff₀ cpos).mpr (by simpa only [mul_comm] using bound)
  rw [div_eq_inv_mul] at h
  linarith

end
end SmallVC
