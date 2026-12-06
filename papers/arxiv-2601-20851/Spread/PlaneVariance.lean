import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Spread
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

/-- A family of q-point blocks in a q²-point plane, meeting pairwise in at
most one point and each having a private point, has size at most q(1+√(q−1)). -/
theorem planar_private_bound (q : ℕ) (hq : 2≤q) (ambient : Fintype.card X=q^2)
    (o : I ↪ X) (P : I → Finset X) (size : ∀ i,(P i).card=q)
    (own : ∀ i,o i∈P i) (privatePoint : ∀ i j,i≠j → o i∉P j)
    (inter : ∀ i j,i≠j → (P i ∩ P j).card≤1) :
    (Fintype.card I:ℝ) ≤ (q:ℝ)*(1+Real.sqrt ((q:ℝ)-1)) := by
  let k : ℝ := Fintype.card I
  let w (i : I) (p : X) : ℝ := if p∈P i then 1 else 0
  let m (p : X) : ℝ := ∑ i,w i p
  have sumw (i : I) : ∑ p,w i p=(q:ℝ) := by simp [w,size]
  have sumprod (i j : I) : ∑ p,w i p*w j p=(((P i ∩ P j).card:ℕ):ℝ) := by
    have hh p : w i p*w j p=if p∈P i ∩ P j then 1 else 0 := by
      by_cases a : p∈P i <;> by_cases b : p∈P j <;> simp [w,a,b]
    simp [hh]
    congr 1
    ext x
    simp
  have first : ∑ p,m p=k*q := by
    unfold m
    rw [sum_comm]
    simp [sumw,k]
  have second : ∑ p,m p^2 ≤ k*((q:ℝ)+k-1) := by
    calc
      ∑ p,m p^2 = ∑ i : I, ∑ j : I, ∑ p : X, w i p*w j p := by
        simp only [m,pow_two,sum_mul,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        simp only [mul_comm]
      _ ≤ ∑ i : I, ∑ j : I, ((if i=j then (q:ℝ)-1 else 0)+1) := by
        gcongr with i _ j _
        rw [sumprod]
        by_cases h : i=j
        · subst j; simp [size]
        · simpa [h] using (show (((P i ∩ P j).card:ℕ):ℝ)≤1 by exact_mod_cast inter i j h)
      _ = _ := by simp [sum_add_distrib,k]; ring
  have total : (Fintype.card X:ℝ)=(q:ℝ)^2 := by exact_mod_cast ambient
  have variance : ∑ p : X, ((q:ℝ)*m p-k)^2 ≤ (q:ℝ)^2*k*(q-1) := by
    have eq p : ((q:ℝ)*m p-k)^2=(q:ℝ)^2*m p^2-2*(q:ℝ)*k*m p+k^2 := by ring
    simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,first,total]
    nlinarith only [mul_le_mul_of_nonneg_left second (sq_nonneg (q:ℝ))]
  have one i : m (o i)=1 := by
    apply (sum_eq_single i (fun j _ hj ↦ if_neg (privatePoint i j hj.symm)) (by simp)).trans
    exact if_pos (own i)
  have lower : k*((q:ℝ)-k)^2 ≤ ∑ p : X, ((q:ℝ)*m p-k)^2 := by
    have inclus := sum_le_sum_of_subset_of_nonneg (s:=univ.map o) (t:=univ)
      (f:=fun p ↦ ((q:ℝ)*m p-k)^2) (subset_univ _) (by intro x _ _; positivity)
    simpa [sum_map,one,k] using inclus
  have hsq := lower.trans variance
  by_cases k0 : k=0
  · change k≤_
    rw [k0]
    positivity
  have hk : 0<k := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm k0)
  have canceled : ((q:ℝ)-k)^2 ≤ (q:ℝ)^2*(q-1) := by
    apply le_of_mul_le_mul_left (a:=k) _ hk
    linarith only [hsq]
  have nonneg : 0≤(q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1≤q))
  have root := Real.sq_sqrt nonneg
  have bound : k-(q:ℝ) ≤ (q:ℝ)*Real.sqrt ((q:ℝ)-1) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [canceled,congrArg ((q:ℝ)^2*·) root]
  change k≤_
  linarith

end
end Spread
