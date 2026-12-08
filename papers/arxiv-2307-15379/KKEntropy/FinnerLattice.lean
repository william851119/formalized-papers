import KKEntropy.Finner
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace KKEntropy
open Finset
open scoped Classical ENNReal NNReal
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ}

private theorem finite_ennreal {V : Fin d→Type*} [∀ i, Fintype (V i)]
    (S : J→Finset (Fin d)) {k : ℕ} (hk : 0<k)
    (cover : ∀ i, k≤(univ.filter (fun j => i∈S j)).card)
    (f : ∀ j, ((i : S j)→V i)→ℝ≥0) :
    (∑ x : ∀ i,V i, ∏ j, (f j (project (S j) x):ℝ≥0∞)^(1/(k:ℝ))) ≤
      ∏ j, (∑ y,(f j y:ℝ≥0∞))^(1/(k:ℝ)) := by
  have bound := finner_finite S hk cover (fun j y => (f j y:ℝ)) (fun j y => (f j y).property)
  have nn : (∑ x : ∀ i,V i, ∏ j, (f j (project (S j) x))^(1/(k:ℝ))) ≤
      ∏ j, (∑ y,f j y)^(1/(k:ℝ)) := by
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_sum,NNReal.coe_prod,NNReal.coe_rpow] using bound
  have lifted := ENNReal.coe_le_coe.mpr nn
  simpa only [ENNReal.ofNNReal_finsetSum,ENNReal.ofNNReal_finsetProd,ENNReal.coe_rpow_of_nonneg _ (by positivity : 0≤1/(k:ℝ))] using lifted

set_option maxHeartbeats 900000 in
/-- Theorem 5.6 on the integer lattice, allowing nonsummable functions.
Every finite set of full tuples is contained in the product of its coordinate
projections, and each marginal sum on this box is bounded by its full sum. -/
theorem theorem5_6 (S : J→Finset (Fin d)) {k : ℕ} (hk : 0<k)
    (cover : ∀ i, k≤(univ.filter (fun j => i∈S j)).card)
    (f : ∀ j, (S j→ℤ)→ℝ≥0) :
    (∑' x : Fin d→ℤ, ∏ j, (f j (fun i => x i):ℝ≥0∞)^(1/(k:ℝ))) ≤
      ∏ j, (∑' y, (f j y:ℝ≥0∞))^(1/(k:ℝ)) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro T
  let B (i : Fin d) := T.image (fun x => x i)
  let F (j : J) (y : (i : S j)→B i) := f j (fun i => (y i:ℤ))
  let e : T ↪ ((i : Fin d)→B i) := ⟨fun x i => ⟨x.val i, mem_image_of_mem _ x.property⟩,
    fun x y h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))⟩
  let W (x : (i : Fin d)→B i) := ∏ j, (F j (project (S j) x):ℝ≥0∞)^(1/(k:ℝ))
  calc
    _ = ∑ x : T, W (e x) := (Finset.sum_coe_sort T (fun x => ∏ j,(f j (fun i => x (i:Fin d)):ℝ≥0∞)^(1/(k:ℝ)))).symm
    _ = ∑ y∈univ.map e,W y := (sum_map ..).symm
    _ ≤ ∑ y,W y := sum_le_univ_sum_of_nonneg (fun _ => zero_le)
    _ ≤ ∏ j,(∑ y,(F j y:ℝ≥0∞))^(1/(k:ℝ)) := finite_ennreal (V:=fun i => ↥(B i)) S hk cover F
    _ ≤ _ := by
      apply prod_le_prod'
      intro j _
      apply ENNReal.rpow_le_rpow _ (by positivity)
      have bound := ENNReal.tsum_comp_le_tsum_of_injective (f:=fun (y : (i : S j)→B i) i => (y i:ℤ))
        (fun _ _ h => funext fun i => Subtype.ext (congrFun h i)) (fun y => (f j y:ℝ≥0∞))
      simpa only [tsum_fintype] using bound

end
end KKEntropy
