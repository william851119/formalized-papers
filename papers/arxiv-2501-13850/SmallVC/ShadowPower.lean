import SmallVC.ShadowCompression
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace SmallVC
open Finset
open scoped Classical FinsetFamily

/-- The power estimate from the Lovász shadow theorem needed in Claim 3.4.
The adjacent integer thresholds in Kruskal–Katona already suffice. -/
theorem shadow_power {n d : ℕ} {G : Finset (Finset (Fin n))}
    (hd : 2 ≤ d) (uniform : Uniform G d) :
    (G.card : ℝ) ≤ (((d-1).factorial : ℝ) * (∂ G).card) ^
      ((d : ℝ) / (d-1 : ℕ)) := by
  classical
  obtain empty|non := G.eq_empty_or_nonempty
  · subst G
    simp only [card_empty,Nat.cast_zero]
    exact Real.rpow_nonneg (by positivity) _
  obtain ⟨A,hA⟩ := non
  have hdn : d ≤ n := by simpa [uniform A hA] using card_le_univ A
  let choices := (Icc d n).filter (fun j => j.choose d ≤ G.card)
  have dmem : d ∈ choices := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hdn⟩,
    by rw [Nat.choose_self]; exact card_pos.mpr ⟨A,hA⟩⟩
  let m := choices.max' ⟨d,dmem⟩
  obtain ⟨interval,enough⟩ := mem_filter.mp (max'_mem choices ⟨d,dmem⟩)
  obtain ⟨dm,mn⟩ := mem_Icc.mp interval
  have next : G.card ≤ (m+1).choose d := by
    by_cases eq : m=n
    · have sub : G ⊆ (univ : Finset (Fin n)).powersetCard d := by
        intro A hA
        exact mem_powersetCard_univ.mpr (uniform A hA)
      apply (card_le_card sub).trans
      simp only [card_powersetCard,card_univ,Fintype.card_fin,eq]
      exact Nat.choose_le_choose d (Nat.le_succ n)
    · by_contra! small
      have h : m+1 ∈ choices := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,small.le⟩
      have impossible : m+1 ≤ m := le_max' choices _ h
      omega
  have sh : m.choose (d-1) ≤ (∂ G).card := by
    exact integer_shadow_lower (by omega) dm mn uniform enough
  let b := m+2-d
  have e : m+1-(d-1) = b := by dsimp [b]; omega
  have co : G.card ≤ b^d := next.trans (Nat.choose_le_sub_pow (m+1) d)
  have root : (b : ℝ)^(d-1) ≤ ((d-1).factorial : ℝ) * (∂ G).card := by
    have h := Nat.pow_le_choose (α := ℝ) (d-1) m
    rw [e] at h
    have pos : (0:ℝ) < (d-1).factorial := by positivity
    have mBound := (div_le_iff₀ pos).mp h
    calc
      _ ≤ _ := mBound
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast sh) pos.le
  have den : (0:ℝ) < (d-1 : ℕ) := by exact_mod_cast (show 0 < d-1 by omega)
  have exp : (0:ℝ) ≤ (d : ℝ)/(d-1 : ℕ) := by positivity
  calc
    (G.card : ℝ) ≤ (b : ℝ)^d := by exact_mod_cast co
    _ = ((b : ℝ)^(d-1))^((d : ℝ)/(d-1 : ℕ)) := by
      rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
      field_simp
    _ ≤ _ := Real.rpow_le_rpow (by positivity) root exp

end SmallVC
