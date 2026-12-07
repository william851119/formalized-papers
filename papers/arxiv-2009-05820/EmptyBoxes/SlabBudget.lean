import EmptyBoxes.SlabAlgorithm
import EmptyBoxes.BudgetWork

namespace EmptyBoxes
open Finset
open scoped Classical

/-- The final deterministic extraction with the published dispersion,
for a candidate list obeying the bounds on the translated construction.
The list of candidates may repeat points. -/
theorem filterSlab_budget {d : ℕ} (hd : 3≤d) (b : ℕ) (xs : List (Point d))
    (cube : ∀ x∈xs,inCube x)
    (count : (xs.length:ℝ)≤((d:ℝ)+1)*(900*Real.log ((∏ i,basePrime d i:ℕ):ℝ))*
      budgetScale d (2*(∏ i,basePrime d i)^11) b)
    (small : dispersion xs.toFinset≤2/(budgetScale d (2*(∏ i,basePrime d i)^11) b:ℝ)) :
    let output := filterSlab (slabTag (by omega : 0<d)) (slabExpand (by omega : 0<d)) b xs
    output.length≤b ∧ (∀ y∈output,inCube y) ∧
      dispersion output.toFinset≤6000*d*(d+1)*Real.log d/((b:ℝ)+1) := by
  let m := 2*(∏ i,basePrime d i)^11
  let q := budgetScale d m b
  let k := xs.length/(b+1)+1
  let E := (d:ℝ)*(d+1)*Real.log d
  have gp : 0<∏ i,basePrime d i := prod_pos (fun i _ => (basePrime_prime d i).pos)
  have mp : 0<m := by dsimp [m]; positivity
  obtain ⟨qp,_,qlarge,_⟩ := budgetScale_bounds (b:=b) (by omega : 0<d) mp
  have qr : (0:ℝ)<q := by exact_mod_cast qp
  have br : (0:ℝ)<b+1 := by positivity
  have count' : (xs.length:ℝ)≤2700*E*q := by
    change (xs.length:ℝ)≤_*(q:ℝ) at count
    have h := mul_le_mul_of_nonneg_right (prime_product_log hd)
      (show 0≤((d:ℝ)+1)*q by positivity)
    dsimp [E]; nlinarith only [count,h]
  have qsize : (b:ℝ)+1≤300*E*q := by
    have h : (b:ℝ)+1≤(budgetFactor d:ℝ)*q := by exact_mod_cast qlarge
    dsimp [E]
    nlinarith only [h,mul_le_mul_of_nonneg_right (budgetFactor_bounds hd).1 qr.le]
  have rounded : (k:ℝ)*((b:ℝ)+1)≤xs.length+((b:ℝ)+1) := by
    exact_mod_cast (show k*(b+1)≤xs.length+(b+1) by
      dsimp [k]; rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _)
  obtain ⟨few,unit,thin⟩ := filterSlab_geometry (by omega : 0<d) b xs cube
  refine ⟨few,unit,(le_div_iff₀ br).mpr ?_⟩
  change _≤(k:ℝ)*dispersion xs.toFinset at thin
  change _≤2/(q:ℝ) at small
  have h := mul_le_mul_of_nonneg_right (thin.trans
    (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg k))) br.le
  rw [show (k:ℝ)*(2/(q:ℝ))*((b:ℝ)+1)=2*(k*((b:ℝ)+1))/q by ring] at h
  have loss : 2*(k*((b:ℝ)+1))/q≤6000*E := (div_le_iff₀ qr).mpr (by nlinarith only [rounded,count',qsize])
  dsimp [E] at loss
  linarith only [h,loss]

end EmptyBoxes
