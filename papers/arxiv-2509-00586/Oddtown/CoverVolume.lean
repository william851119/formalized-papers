import Oddtown.FourierBasic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Oddtown
open Finset
open scoped Classical
noncomputable section

def shortVectors (I : Type*) [Fintype I] (p : ℕ) [NeZero p] (σ : ℝ) : Finset (I→ZMod p) :=
  univ.filter fun x => (∑ i, (x i).valMinAbs.natAbs^2 : ℕ) ≤ σ

private theorem magnitude_fiber (p : ℕ) [NeZero p] (k : ℕ) :
    ((univ : Finset (ZMod p)).filter (fun x => x.valMinAbs.natAbs=k)).card ≤ 2^k := by
  let F := (univ : Finset (ZMod p)).filter (fun x => x.valMinAbs.natAbs=k)
  by_cases zero : k=0
  · subst k
    have sub : F⊆{0} := by
      intro x hx
      have h := (mem_filter.mp hx).2
      exact mem_singleton.mpr ((ZMod.valMinAbs_eq_zero x).mp (Int.natAbs_eq_zero.mp h))
    change F.card≤2^0
    simpa only [card_singleton,pow_zero] using card_le_card sub
  · by_cases empty : F=∅
    · change F.card≤_
      simp [empty]
    obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have sub : F ⊆ {v,-v} := by
      intro x hx
      have same : x.valMinAbs.natAbs=v.valMinAbs.natAbs :=
        (mem_filter.mp hx).2.trans (mem_filter.mp hv).2.symm
      simpa using ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mp same
    have cap : ({v,-v} : Finset (ZMod p)).card≤2 := by
      simpa only [card_singleton] using card_insert_le v ({-v} : Finset (ZMod p))
    exact (card_le_card sub).trans (cap.trans (le_self_pow (by decide) zero))

private theorem coordinate_weight (p : ℕ) [NeZero p] {q : ℝ} (pos : 0<q) (below : q<1) :
    (∑ x : ZMod p, (q/2)^(x.valMinAbs.natAbs^2)) ≤ (1-q)⁻¹ := by
  let m := fun x : ZMod p => x.valMinAbs.natAbs
  let t := q/2
  have tp : 0<t := by dsimp [t]; positivity
  have ts : t≤1 := by dsimp [t]; linarith
  have grouped := sum_fiberwise_of_maps_to' (s:=univ) (t:=range (p+1)) (g:=m)
    (fun x _ => mem_range.mpr (by have := x.natAbs_valMinAbs_le; dsimp [m]; omega)) (fun k => t^(k^2))
  change (∑ x : ZMod p, t^(m x^2)) ≤ _
  rw [←grouped]
  refine le_trans (sum_le_sum (g:=fun k => q^k) ?_) ?_
  · intro k hk
    have h1 : ((univ.filter (fun x => m x=k)).card:ℝ)≤(2:ℝ)^k := by exact_mod_cast magnitude_fiber p k
    have kk : k≤k^2 := by
      by_cases z : k=0
      · simp [z]
      · exact le_self_pow (by omega) (by decide)
    have h2 : t^(k^2)≤t^k := pow_le_pow_of_le_one tp.le ts kk
    simp only [sum_const,nsmul_eq_mul]
    calc _ ≤ (2:ℝ)^k*t^k := mul_le_mul h1 h2 (pow_nonneg tp.le _) (by positivity)
         _ = _ := by rw [←mul_pow]; congr 1; dsimp [t]; ring
  · rw [←one_div]
    apply (le_div_iff₀ (by linarith : 0<1-q)).mpr
    have identity := geom_sum_mul q (p+1)
    nlinarith only [identity,pow_nonneg pos.le (p+1)]

/-- Weighted counting of centered vectors of energy at most σ. Each
positive magnitude has at most two signs, and a zero magnitude has one.
Summing the resulting geometric series works for real σ. -/
theorem short_vector_weight (I : Type*) [Fintype I] (p : ℕ) [NeZero p]
    (σ q : ℝ) (qp : 0<q) (qu : q<1) :
    ((shortVectors I p σ).card:ℝ)*(q/2)^σ ≤ ((1-q)⁻¹)^(Fintype.card I) := by
  let t := q/2
  let weight (x : I→ZMod p) := ∏ i, t^((x i).valMinAbs.natAbs^2)
  have tp : 0<t := by dsimp [t]; positivity
  have bound {x : I→ZMod p} (hx : x∈shortVectors I p σ) : t^σ ≤ weight x := by
    have low := (mem_filter.mp hx).2
    have cmp := Real.rpow_le_rpow_of_exponent_ge tp (by dsimp [t]; linarith : t≤1) low
    simpa only [Real.rpow_natCast,Finset.prod_pow_eq_pow_sum,weight] using cmp
  have sumBound : ((shortVectors I p σ).card:ℝ)*t^σ ≤ ∑ x : I→ZMod p, weight x := by
    calc
      _ = ∑ _x ∈ shortVectors I p σ, t^σ := by simp
      _ ≤ ∑ x∈shortVectors I p σ, weight x := sum_le_sum (fun _ hx => bound hx)
      _ ≤ ∑ x : I→ZMod p, weight x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro x _ _; dsimp [weight]; positivity)
  apply sumBound.trans
  change (∑ x : I→ZMod p, ∏ i, t^((x i).valMinAbs.natAbs^2))≤_
  rw [←Fintype.prod_sum (fun (_ : I) (x : ZMod p) => t^(x.valMinAbs.natAbs^2))]
  simpa only [prod_const,card_univ] using prod_le_prod (s:=univ (α:=I))
    (f:=fun _ => ∑ x : ZMod p, t^(x.valMinAbs.natAbs^2)) (g:=fun _ => (1-q)⁻¹)
    (fun _ _ => sum_nonneg (fun _ _ => pow_nonneg tp.le _)) (fun _ _ => coordinate_weight p qp qu)

end
end Oddtown
