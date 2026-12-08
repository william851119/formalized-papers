import KKEntropy.Joints.Priority
import KKEntropy.Joints.Polytope
import KKEntropy.Joints.Balancing

namespace KKEntropy.Joints
open Finset Kakeya
open scoped Classical
noncomputable section

private theorem beta_inequality {n m w W r x : ℝ} (hw : 0<w) (hW : 0<W)
    (bound : (m+1)*n + (r-n)/w*W ≤ n + m*(r-x)) :
    x + (1-m*w/W)*(r-x) ≤ (1-m*w/W)*n := by
  have h := mul_le_mul_of_nonneg_right bound hw.le
  rw [add_mul,show ((r-n)/w*W)*w=(r-n)*W by field_simp] at h
  calc
    _ = (r*W-m*w*(r-x))/W := by field_simp; ring
    _ ≤ (n*W-m*w*n)/W := by
      apply div_le_div_of_nonneg_right _ hW.le
      linarith only [h]
    _ = _ := by field_simp

namespace Configuration
variable {K P L : Type*} [Field K] [Fintype P] {d : ℕ}
    (C : Configuration K P L d)

theorem sum_weight_pos (z : P → ℝ) (positive : ∀ p,0<z p) (p : P) (i : Fin d) :
    0 < ∑ q∈C.linePoints (C.pick p i), z q := by
  apply Finset.sum_pos (fun q _ => positive q)
  exact ⟨p,(C.mem_linePoints ..).2 ((C.mem_star ..).2 ⟨i,rfl⟩)⟩

/-- Every lattice test lies in the printed priority polytope. This one-sided
estimate remains true when an early priority gives a negative formal order,
since the natural ceiling counts zero visits in that case. -/
theorem normalized_mem {n : ℕ} (hn : 0<n) (z : P → ℝ) (positive : ∀ p,0<z p)
    (p : P) {a : Exponent d} (test : a∈C.tests n z p) :
    (fun i => (a i:ℝ)/n) ∈ S (C.beta z p) 1 := by
  obtain ⟨ad,lines⟩ := mem_filter.mp test
  have ad' := mem_boundedExponents.mp ad
  have npos : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have sum : (∑ i, (a i:ℝ)/n) = (a.degree:ℝ)/n := by
    rw [← Finset.sum_div, Finsupp.degree_eq_sum,Nat.cast_sum]
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) npos.le,
    sum ▸ (div_le_one npos).2 (by exact_mod_cast ad'),?_⟩
  intro i
  let l := C.pick p i
  let points := C.linePoints l
  let W := ∑ q∈points, z q
  let m := C.lineWeight l
  have Wpos : 0<W := C.sum_weight_pos z positive p i
  have p_in : p∈points := (C.mem_linePoints ..).2 ((C.mem_star ..).2 ⟨i,rfl⟩)
  have card : (points.card:ℝ)=(m:ℝ)+1 := by
    have eq : points.card=m+1 := (Nat.sub_add_cancel (card_pos.mpr ⟨p,p_in⟩)).symm
    exact_mod_cast eq
  have term : a i≤a.degree := by
    rw [Finsupp.degree_eq_sum]
    exact single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)
  let t := priority n (z p) a.degree
  have visits : (∑ q∈points, ((n:ℝ)+t*z q)) ≤
      ∑ q∈points, (previous n (z q) t:ℝ) := sum_le_sum fun _ _ => Nat.le_ceil _
  have cap : (∑ q∈points, (previous n (z q) t:ℝ)) ≤ (n:ℝ) + (m:ℝ)*(a.degree-a i:ℝ) := by
    rw [← Nat.cast_sub term]
    exact_mod_cast lines i
  have bounds := visits.trans cap
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card,← mul_sum] at bounds
  have calcβ := beta_inequality (positive p) Wpos bounds
  change (a i:ℝ)/n + C.beta z p i * ((∑ j,(a j:ℝ)/n) - (a i:ℝ)/n) ≤ C.beta z p i
  rw [sum,← sub_div,← mul_div_assoc,← add_div,div_le_iff₀ npos]
  exact calcβ

end Configuration
end
end KKEntropy.Joints
