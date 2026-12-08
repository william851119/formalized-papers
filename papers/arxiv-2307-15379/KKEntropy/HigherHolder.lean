import KKEntropy.Higher
import KKEntropy.Finner
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

namespace KKEntropy.Higher
open Finset Real
open scoped Classical
noncomputable section

private def evalAt {α X : Type*} [Subsingleton α] (a : α) : (α→X) ≃ X :=
  ⟨fun f => f a,fun x _ => x,fun f => funext fun i => congrArg f (Subsingleton.elim a i),fun _ => rfl⟩

/-- One-coordinate instance of the finite Hölder inequality, in the form
used to average bounds on the links at the distinguished vertex. -/
theorem holder_columns {V : Type*} [Fintype V] {m : ℕ} (hm : 0<m)
    (L : V→Fin m→ℝ) (pos : ∀v i,0≤L v i) :
    (∑ v, ∏ i, (L v i)^((m:ℝ)⁻¹)) ≤ ∏ i, (∑ v, L v i)^((m:ℝ)⁻¹) := by
  classical
  let S : Fin m→Finset (Fin 1) := fun _ => univ
  let a (i : Fin m) : S i := ⟨0,mem_univ _⟩
  let f (i : Fin m) (u : S i→V) := L (u (a i)) i
  have bound := finner_finite (V := fun _ : Fin 1 => V) S hm
    (by intro i; have e : i=0 := Subsingleton.elim _ _; simp [S,e]) f (fun i u => pos _ _)
  simp only [one_div] at bound
  have left : (∑ x : Fin 1→V, ∏ i, (f i (project (S i) x))^((m:ℝ)⁻¹)) =
      ∑ v, ∏ i, (L v i)^((m:ℝ)⁻¹) := (evalAt (X := V) (0:Fin 1)).sum_comp (fun v => ∏ i,(L v i)^((m:ℝ)⁻¹))
  have right (i : Fin m) : (∑ y, f i y) = ∑ v, L v i := (evalAt (X := V) (a i)).sum_comp (fun v => L v i)
  simpa only [left,right] using bound

theorem sum_local_powers {V : Type*} [Fintype V] {m : ℕ} (hm : 0<m)
    (T : V→ℝ) (L : V→Fin m→ℝ) (A : ℝ)
    (tpos : ∀v,0≤T v) (lpos : ∀ v i,0≤L v i) (apos : 0≤A)
    (localBound : ∀ v,(T v)^m ≤ A*∏ i,L v i) :
    (∑ v,T v)^m ≤ A * ∏ i, ∑ v,L v i := by
  let p : ℝ := (m:ℝ)⁻¹
  have pp : 0≤p := inv_nonneg.mpr (Nat.cast_nonneg m)
  have row (v : V) : T v ≤ A^p * ∏ i,(L v i)^p := by
    have root := rpow_le_rpow (pow_nonneg (tpos v) _) (localBound v) pp
    simpa only [p,pow_rpow_inv_natCast (tpos v) hm.ne', mul_rpow apos (prod_nonneg fun i _ => lpos v i),
      ←Real.finsetProd_rpow univ (L v) (fun i _ => lpos v i)] using root
  have pooled := (sum_le_sum (s := univ) (fun v _ => row v)).trans_eq (mul_sum ..).symm
  apply (pow_le_pow_left₀ (sum_nonneg fun v _ => tpos v) (pooled.trans
    (mul_le_mul_of_nonneg_left (holder_columns hm L lpos) (rpow_nonneg apos _))) m).trans_eq
  rw [mul_pow,rpow_inv_natCast_pow apos hm.ne',←prod_pow]
  apply congrArg (A*·)
  apply prod_congr rfl
  intro i _
  exact rpow_inv_natCast_pow (sum_nonneg fun v _ => lpos v i) hm.ne'

end
end KKEntropy.Higher
