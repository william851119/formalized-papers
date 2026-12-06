import Spread.MarkedPoints
import Spread.Vanishing
import Spread.GlobalRanks
import Spread.Moment
import Spread.IncidenceBound

namespace Spread
open Filter Kakeya
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] {s : ℕ}

/-- Lemma 4.4 for the actual incidences in a normalized spread configuration. -/
theorem normalized_moment (hs : 0<s) (γ : ℕ) (hγ : 0<γ) (a b : ι → Fin s → F)
    (ainj : Function.Injective a) (spread : PointsSpread a) (T : ι → Finset F)
    (size : ∀ i, (T i).card=γ) (away : ∀ i, (0:F) ∉ T i) :
    let m := fun p : ↥(markedPoints a b T) ↦ (slopesAt a b T p).card
    ∑ p, (m p:ℝ)*(lineRoot s (m p)-1) ≤ (Fintype.card ι:ℝ)*(lineRoot s (Fintype.card ι)-1) := by
  classical
  let P := markedPoints a b T
  let m (p : ↥P) := (slopesAt a b T p).card
  change ∑ p, (m p:ℝ)*_ ≤ _
  by_cases empty : Fintype.card ι=0
  · letI := Fintype.card_eq_zero_iff.mp empty
    have pe : P=∅ := by simp [P,markedPoints]
    haveI : IsEmpty ↥P := pe ▸ inferInstanceAs (IsEmpty ↥(∅ : Finset (Fin (s+1) → F)))
    simp
  let c := ⌈lineRoot s (Fintype.card ι)⌉₊ + ∑ p, ⌈lineRoot s (m p)⌉₊
  have height (p : ↥P) : lineRoot s (m p) ≤ c := by
    apply (Nat.le_ceil _).trans (Nat.cast_le.mpr _)
    have H := Finset.single_le_sum (s:=Finset.univ) (f:=fun p : ↥P ↦ ⌈lineRoot s (m p)⌉₊)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
    exact H.trans (Nat.le_add_left _ _)
  have room : lineRoot s (Fintype.card ι) ≤ (γ:ℝ)*c := by
    have le : ⌈lineRoot s (Fintype.card ι)⌉₊ ≤ c := Nat.le_add_right ..
    have γone : (1:ℝ)≤γ := by exact_mod_cast hγ
    exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr le).trans (le_mul_of_one_le_left (Nat.cast_nonneg c) γone))
  refine lemma_four_four_from_counts F hs hγ (Nat.pos_of_ne_zero empty) m
    (slope_count_pos a b T) (incidence_mass a b T ainj γ size) c room height ?_
  intro ε hε _
  obtain ⟨n₀,h⟩ := lemma_four_three a b spread T γ hγ size away (c:ℝ) ε hε
  filter_upwards [eventually_gt_atTop n₀] with n hn
  apply global_count (c:=(c:ℝ)) (by omega : 0<n) (fun p : ↥P ↦ p.val) (fun p ↦ slopesAt a b T p)
    (fun p ↦ lineRoot s (m p)) (fun p ↦ zero_lt_one.trans_le (one_le_lineRoot s (slope_count_pos a b T p)))
  intro f space conditions
  apply h n hn f space
  intro j t ht
  let p : ↥P := ⟨_,(mem_markedPoints ..).mpr ⟨j,t,ht,rfl⟩⟩
  have hb : b j ∈ slopesAt a b T p := (mem_slopesAt ..).mpr ⟨j,t,ht,rfl,rfl⟩
  exact (jointOrder_iff_coefficients ..).mpr ((mem_realPointSpace ..).mp (conditions p) (b j) hb)

/-- Theorem 4.1 in normalized coordinates. -/
theorem normalized_size_bound {q : ℕ} (hs : 0<s) (hq : 2≤q) (a b : ι → Fin s → F)
    (ainj : Function.Injective a) (spread : PointsSpread a) (T : ι → Finset F)
    (size : ∀ j, (T j).card=q-1) (away : ∀ j, (0:F) ∉ T j)
    (room : (markedPoints a b T).card + Fintype.card ι ≤ q^(s+1)) :
    (Fintype.card ι:ℝ) ≤ (2*((s+1:ℕ):ℝ))*(q:ℝ)^(((s+1:ℕ):ℝ)-1/((s+1:ℕ):ℝ)) := by
  let P := markedPoints a b T
  let m := fun p : ↥P ↦ (slopesAt a b T p).card
  apply spread_incidence_bound (Finset.univ : Finset ↥P) m (by omega) hq
  · simpa [P] using room
  · exact incidence_mass a b T ainj _ size
  · simpa [m,P,lineRoot] using normalized_moment hs (q-1) (by omega) a b ainj spread T size away

end
end Spread
