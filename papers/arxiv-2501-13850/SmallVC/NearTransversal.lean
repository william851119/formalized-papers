import SmallVC.LinkEstimate
import SmallVC.LinkVC
import Mathlib.Tactic.FieldSimp

namespace SmallVC
open Finset
open scoped Classical
noncomputable section

private theorem threshold_estimate {n d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (hsn : s ≤ n)
    (X Y : Fin n → ℝ) (xpos : ∀ v, 0 ≤ X v)
    {D C : ℝ} (dp : 0 ≤ D) (cp : 0 < C)
    (total : ∑ v, X v ≤ D*(n:ℝ)^(d-1))
    (localBound : ∀ v, Y v ≤ C*((X v)^linkExponent d + (n:ℝ)^(((d-2:ℕ):ℝ)*linkExponent d))) :
    ∃ J : Finset (Fin n), J.Nonempty ∧ (J.card:ℝ) ≤ (D+1)*s ∧
      ∑ v, Y v ≤ ∑ v∈J, Y v + (C*(D+1))*((s:ℝ)^(-1/((d:ℝ)-1))*(n:ℝ)^d +
        (n:ℝ)^((d:ℝ)-1/((d:ℝ)-1))) := by
  have dn : (1:ℝ) < d := by exact_mod_cast (show 1<d by omega)
  have de : (d:ℝ)-1 ≠ 0 := (sub_pos.mpr dn).ne'
  have sn : (0:ℝ) < s := by exact_mod_cast (show 0<s by omega)
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have dm1 : ((d-1:ℕ):ℝ) = (d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤d)]; norm_num
  have dm2 : ((d-2:ℕ):ℝ) = (d:ℝ)-2 := by rw [Nat.cast_sub hd]; norm_num
  let q := 1/((d:ℝ)-1)
  let N := (n:ℝ)^(d-1)
  let t := N/s
  let E := (n:ℝ)^(((d-2:ℕ):ℝ)*linkExponent d)
  let K := (univ : Finset (Fin n)).filter (fun v => t ≤ X v)
  have npos : 0<N := pow_pos nn _
  have tp : 0<t := div_pos npos sn
  have qp : 0<q := by dsimp [q]; positivity
  have pval : linkExponent d = 1+q := by
    dsimp [linkExponent,q]
    rw [dm1]
    field_simp [de]
    ring
  have each (v : Fin n) (hv : v ∈ K) : t ≤ X v := (mem_filter.mp hv).2
  have charge : (K.card:ℝ)*t ≤ ∑ v, X v := calc
    _ = ∑ _∈K, t := by simp
    _ ≤ ∑ v∈K, X v := sum_le_sum each
    _ ≤ ∑ v, X v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => xpos v)
  have size : (K.card:ℝ) ≤ D*s := by
    have near := charge.trans total
    change (K.card:ℝ)*(N/s) ≤ D*N at near
    rw [← mul_div_assoc,div_le_iff₀ sn] at near
    exact le_of_mul_le_mul_right (a := N) (by linarith only [near, mul_right_comm D N (s:ℝ)]) npos
  let a : Fin n := ⟨0,by omega⟩
  let J := insert a K
  have Jsz : (J.card:ℝ) ≤ (D+1)*s := by
    have add : J.card ≤ K.card+1 := card_insert_le ..
    have r : (J.card:ℝ) ≤ (K.card:ℝ)+1 := by exact_mod_cast add
    have one : (1:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  refine ⟨J,⟨a,mem_insert_self ..⟩,Jsz,?_⟩
  have tr : t^q = (n:ℝ)*(s:ℝ)^(-q) := by
    dsimp [t,N]
    rw [Real.div_rpow (by positivity) sn.le,← Real.rpow_natCast,← Real.rpow_mul nn.le,
      dm1,show ((d:ℝ)-1)*q=1 by dsimp [q]; field_simp [de],Real.rpow_one,Real.rpow_neg sn.le]
    exact div_eq_mul_inv ..
  have Ep : 0 ≤ E := Real.rpow_nonneg nn.le _
  have en : (n:ℝ)*E = (n:ℝ)^((d:ℝ)-q) := by
    dsimp [E]
    rw [← Real.rpow_one_add' nn.le (by rw [pval]; positivity : 1+((d-2:ℕ):ℝ)*linkExponent d ≠ 0)]
    congr 1
    dsimp [q,linkExponent]
    rw [dm1,dm2]
    field_simp [de]
    ring
  have prodN : (n:ℝ)*N = (n:ℝ)^d := by
    dsimp [N]
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤d)]
  let f := fun v => C*((n:ℝ)*(s:ℝ)^(-q)*X v+E)
  have one (v : Fin n) (out : v ∈ Jᶜ) : Y v ≤ f v := by
    have absent : v ∉ K := fun h => (mem_compl.mp out) (mem_insert_of_mem h)
    have sm : X v ≤ t := le_of_not_ge fun h => absent (mem_filter.mpr ⟨mem_univ _,h⟩)
    have sub : (X v)^linkExponent d ≤ (n:ℝ)*(s:ℝ)^(-q)*X v := by
      rw [pval,add_comm,Real.rpow_add_one' (xpos _) (by positivity),← tr]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (xpos _) sm qp.le) (xpos _)
    exact (localBound v).trans (mul_le_mul_of_nonneg_left (add_le_add sub (le_refl E)) cp.le)
  have remainder : ∑ v∈Jᶜ, Y v ≤ ∑ v, f v := by
    apply (sum_le_sum one).trans
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro v _ _
    dsimp only [f]
    positivity [xpos v]
  have sTerm : 0 ≤ (s:ℝ)^(-q) := Real.rpow_nonneg sn.le _
  have coefficient : 0 ≤ (n:ℝ)*(s:ℝ)^(-q) := mul_nonneg nn.le sTerm
  have sumf : ∑ v, f v = C*((n:ℝ)*(s:ℝ)^(-q)*(∑ v, X v)+(n:ℝ)*E) := by
    simp [f,← mul_sum,sum_add_distrib]
  have rest : ∑ v∈Jᶜ, Y v ≤ (C*(D+1))*((s:ℝ)^(-q)*(n:ℝ)^d + (n:ℝ)^((d:ℝ)-q)) := by
    calc
      _ ≤ _ := remainder
      _ = _ := sumf
      _ ≤ C*((n:ℝ)*(s:ℝ)^(-q)*(D*N)+(n:ℝ)*E) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left total coefficient) le_rfl) cp.le
      _ = C*(D*((s:ℝ)^(-q)*(n:ℝ)^d)+(n:ℝ)^((d:ℝ)-q)) := by rw [← prodN,← en]; ring
      _ ≤ _ := by
        have non1 : 0 ≤ (s:ℝ)^(-q)*(n:ℝ)^d := mul_nonneg sTerm (by positivity)
        have non2 := Real.rpow_nonneg nn.le ((d:ℝ)-q)
        nlinarith [mul_nonneg cp.le non1,mul_nonneg (mul_nonneg cp.le dp) non2]
  have split := sum_add_sum_compl J Y
  rw [← split]
  simpa only [q,neg_div] using add_le_add (le_refl (∑ v∈J, Y v)) rest

/-- Lemma 3.5. Summing the complementary links over O(s) vertices accounts
for almost all members. The lower bound on |F| is the standing reduction
at the beginning of Section 3. -/
theorem lemma3_5 (d : ℕ) (hd : 2 ≤ d) :
    ∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧ ∀ {n : ℕ} (s : ℕ), 1 ≤ s → s ≤ n →
      ∀ (F : Finset (Finset (Fin n))) (B : Finset (Fin n) → Finset (Fin n)),
      Uniform F (d+1) → (∀ A ∈ F, LargestMissing F A (B A)) → (n-1).choose d ≤ F.card →
      ∃ J : Finset (Fin n), J.Nonempty ∧ (J.card:ℝ) ≤ c*s ∧
        (F.card:ℝ) ≤ (∑ v∈J, ((linkY F B v).card:ℝ)) +
          C*((s:ℝ)^(-1/((d:ℝ)-1))*(n:ℝ)^d + (n:ℝ)^((d:ℝ)-1/((d:ℝ)-1))) := by
  let M := ((d+3)*(d+1)+1)^(d+1)
  let D := d+d*d*M
  refine ⟨(D:ℝ)+1,linkConstant d M*((D:ℝ)+1),by linarith [Nat.cast_nonneg (α:=ℝ) D],
    mul_pos (linkConstant_pos ..) (by positivity),?_⟩
  intro n s hs hsn F B un largest dense
  let X := fun v => (n-1).choose (d-1) - (linkX F B v).card
  let Y := fun v => (linkY F B v).card
  have missing (A) (ha : A∈F) := (largest A ha).1
  have fib := claim3_2 un largest
  have cap := claim3_3_card (by omega) un missing
  have sumNat := sum_link_deficit (hs.trans hsn) hd un missing fib cap dense
  have total : (∑ v, (X v:ℝ)) ≤ (D:ℝ)*(n:ℝ)^(d-1) := by exact_mod_cast sumNat
  obtain ⟨J,non,sz,hJ⟩ := threshold_estimate hd hs hsn (fun v => (X v:ℝ)) (fun v => (Y v:ℝ))
    (fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg D)
    (linkConstant_pos d M) total (claim3_4 (hs.trans hsn) hd un missing fib)
  refine ⟨J,non,sz,?_⟩
  have le : (F.card:ℝ) ≤ ∑ v, (Y v:ℝ) := by exact_mod_cast card_le_sum_linkY missing
  exact le.trans hJ

end
end SmallVC
