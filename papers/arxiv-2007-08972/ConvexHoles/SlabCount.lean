import ConvexHoles.HoleCount
import Mathlib.Analysis.Asymptotics.Defs

namespace ConvexHoles
open Finset Filter Asymptotics
noncomputable section
open scoped Classical Topology

theorem IsHole.subset_vertices {d : ℕ} {V A B : Finset (Space d)} (hole : IsHole V A)
    (ba : B⊆A) : IsHole V B := by
  obtain ⟨av,conv,empty⟩ := hole
  have hull := convexHull_mono (𝕜:=ℝ) (coe_subset.mpr ba)
  refine ⟨ba.trans av,fun b hb => ?_,empty.mono_right (interior_mono hull)⟩
  exact inter_extremePoints_subset_extremePoints_of_subset hull
    ⟨subset_convexHull ℝ _ hb, conv b (ba hb)⟩

theorem guaranteed_downward {d k l : ℕ} (g : GuaranteedHole d k) (lk : l≤k) :
    GuaranteedHole d l := by
  obtain ⟨N,g⟩ := g
  refine ⟨N,?_⟩
  intro V size gp
  obtain ⟨A,card,hole⟩ := g V size gp
  obtain ⟨B,ba,sz⟩ := exists_subset_card_eq (card ▸ lk : l≤A.card)
  exact ⟨B,sz,hole.subset_vertices ba⟩

theorem guaranteed_of_le_size {d l : ℕ} (pos : 0<l) (le : l≤guaranteedSize d) :
    GuaranteedHole d l := by
  let S := {k | GuaranteedHole d k}
  have nonempty : S.Nonempty := by
    refine ⟨0,0,fun V _ _ => ⟨∅,rfl,?_⟩⟩
    simp [IsHole, ConvexPosition, convInterior]
  by_cases bounded : BddAbove S
  · exact guaranteed_downward (Nat.sSup_mem nonempty bounded : sSup S∈S) le
  · change l≤sSup S at le
    rw [Nat.sSup_of_not_bddAbove bounded] at le
    omega

/-- Disjoint slabs of K points each give distinct holes in the original
configuration. The integer bound keeps the discarded final slab explicit. -/
theorem slab_count {d l K : ℕ} (hl : 0<l) (hK : 0<K)
    (has : ∀ W : Finset (Space d), K≤W.card → GeneralPosition W →
        ∃ A : Finset (Space d), A.card=l ∧ IsHole W A)
    (V : Finset (Space d)) (gp : GeneralPosition V) : V.card/K ≤ (holes V l).card := by
  by_cases fit : K≤V.card
  · obtain ⟨W,sub,cardW,both⟩ := cut_holes V K fit
    let R := V\W
    have cardR : R.card=V.card-K := by simp [R,card_sdiff_of_subset sub,cardW]
    obtain ⟨A,sz,hole⟩ := has W cardW.ge (generalPosition_subset gp sub)
    have aW := mem_holes.mpr ⟨sz,hole⟩
    have separate : A ∉ holes R l := by
      intro h
      obtain ⟨z,hz⟩ := card_pos.mp (sz ▸ hl : 0<A.card)
      exact (mem_sdiff.mp ((mem_holes.mp h).2.1 hz)).2 (hole.1 hz)
    have inc : insert A (holes R l) ⊆ holes V l :=
      insert_subset ((both l).1 aW) (both l).2
    have count := card_le_card inc
    rw [card_insert_of_notMem separate] at count
    have rest := slab_count hl hK has R (generalPosition_subset gp sdiff_subset)
    rw [cardR] at rest
    rw [Nat.div_eq_sub_div hK fit]
    omega
  · rw [Nat.div_eq_of_lt (lt_of_not_ge fit)]
    exact Nat.zero_le _
termination_by V.card
decreasing_by rw [cardR]; exact Nat.sub_lt (hK.trans_le fit) hK

/-- The first counting observation in §3: for every positive l≤h(d), the
minimum number of l-holes grows at least linearly in n. -/
theorem linear_hole_count {d l : ℕ} (hd : 0<d) (hl : 0<l) (le : l≤guaranteedSize d) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, c*n ≤ leastHoleCount d l n := by
  obtain ⟨k,g⟩ := guaranteed_of_le_size hl le
  let K := k+1
  have pos : 0<K := by dsimp [K]; omega
  have rp : 0 < (K:ℝ) := by exact_mod_cast pos
  refine ⟨1/(2*K),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop K] with n big
  obtain ⟨V,sz,gp,count⟩ := leastHoleCount_attained hd l n
  have divbound := slab_count hl pos (fun W size => g W (by dsimp [K] at size; omega)) V gp
  rw [sz,count] at divbound
  have one : 1≤n/K := (Nat.le_div_iff_mul_le pos).mpr (by simpa using big)
  have sm : n%K < K := Nat.mod_lt _ pos
  have eq := Nat.mod_add_div n K
  have product : K ≤ K*(n/K) := by simpa using Nat.mul_le_mul_left K one
  have nbd : n ≤ 2*K*(leastHoleCount d l n) := by
    have gain := Nat.mul_le_mul_left K divbound
    rw [Nat.mul_assoc]
    omega
  have realBd : (n:ℝ) ≤ 2*(K:ℝ)*(leastHoleCount d l n) := by exact_mod_cast nbd
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

end
end ConvexHoles
