import BrownErdosSos.AlterationAverages
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section

theorem average_sub {I : Type*} [Fintype I] (p : I→ℝ) (f g : Finset I→ℝ) :
    average p (fun ω=>f ω-g ω)=average p f-average p g := by
  simp only [average,mul_sub,sum_sub_distrib]

theorem average_scale {I : Type*} [Fintype I] (p : I→ℝ) (c : ℝ) (f : Finset I→ℝ) :
    average p (fun ω=>c*f ω)=c*average p f := by
  simp only [average,mul_sum]
  exact sum_congr rfl (fun _ _=>by ring)

theorem realize_average {I : Type*} [Fintype I] (p : I→ℝ) (valid : ∀i,0≤p i ∧ p i≤1)
    (f : Finset I→ℝ) : ∃ω,average p f≤f ω := by
  let U := (univ : Finset I).powerset
  obtain ⟨ω,_,upper⟩ := exists_max_image U f ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨ω,?_⟩
  calc average p f ≤ ∑z∈U,Nibble.weight univ p z*f ω := by
         exact sum_le_sum fun z hz=>mul_le_mul_of_nonneg_left (upper z hz)
           (Nibble.weight_nonneg (fun i _=>valid i) (subset_univ z))
       _ = f ω := by simp only [U,←sum_mul,Nibble.prob_total,one_mul]

/-- The weighted first moment in Lemma 3.13 yields both inequalities in (6)
for the same realization of the map coins and dangerous-set coins. -/
theorem simultaneous_choice {I : Type*} [Fintype I] (p : I→ℝ) (valid : ∀i,0≤p i ∧ p i≤1)
    (X Y Z : Finset I→ℕ) {v b Λ : ℝ} (vpos : 0<v) (bpos : 0<b) (Λpos : 0<Λ)
    (ex : average p (fun ω=>X ω)=v) (ey : average p (fun ω=>Y ω)≤v/4)
    (ez : average p (fun ω=>Z ω)=b*v/Λ) :
    ∃ω, v/2≤(X ω:ℝ)-Y ω ∧ (Z ω:ℝ)≤(4*b/Λ)*((X ω:ℝ)-Y ω) := by
  let d := Λ/(4*b)
  obtain ⟨ω,gain⟩ := realize_average p valid (fun ω=>(X ω:ℝ)-Y ω-d*Z ω)
  rw [average_sub,average_sub,average_scale,ex,ez] at gain
  have fee : d*(b*v/Λ)=v/4 := by dsimp [d]; field_simp
  rw [fee] at gain
  have dpos : 0<d := div_pos Λpos (by linarith)
  have base : v/2≤(X ω:ℝ)-Y ω-d*Z ω := by linarith
  refine ⟨ω,by linarith [mul_nonneg dpos.le (Nat.cast_nonneg (Z ω))],?_⟩
  apply (le_div_iff₀' Λpos).mpr ?_ |> fun h=> (show (Z ω:ℝ)≤4*b*((X ω:ℝ)-Y ω)/Λ from h).trans_eq (by ring)
  have low : d*Z ω≤(X ω:ℝ)-Y ω := by linarith
  rw [show d*(Z ω:ℝ)=Λ*(Z ω:ℝ)/(4*b) by dsimp [d]; ring] at low
  linarith [(div_le_iff₀ (by linarith : 0<4*b)).mp low]

end
end BrownErdosSos.Alteration
