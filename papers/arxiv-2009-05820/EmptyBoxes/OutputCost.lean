import EmptyBoxes.OutputMain

namespace EmptyBoxes
open Finset

/-- Include the affine transformations and cube clipping of all proposed
points and the final tally/scan/filter in the deterministic operation
bound. A coordinate update has bounded arithmetic cost. -/
theorem deterministic_work {d b : ℕ} (hd : 3≤d) (hb : 0<b) :
    let p := basePrime d
    let s := inputScale d b
    let vs := preparedVectors p (basePrime_prime d) s
    let k := vs.length/(b+1)+1
    let emitted := (emittedVectors p (basePrime_prime d) s).length
    let output := filterSlab (vectorTag (by omega : 0<d)) (expandVector (by omega : 0<d)) b vs
    (preprocessingProbes p:ℝ)+((d:ℝ)+1)*coordinateVisits p (basePrime_prime d) s+
      (12*d+4)*((d:ℝ)+1)*emitted+
      (10+k+8*vs.length+3*(chooseSlab k b (vs.map (vectorTag (by omega : 0<d) k))).2+
        (d+2)*output.length:ℕ) ≤ 30000*(d:ℝ)^(187*d)+10000*d*b := by
  let p := basePrime d
  let g := ∏ i,p i
  let m := 2*g^11
  let q := budgetScale d m b
  let s := inputScale d b
  let vs := preparedVectors p (basePrime_prime d) s
  let raw := (emittedVectors p (basePrime_prime d) s).length
  let D := (d:ℝ)^(37*d)
  have bu : budget g s=q := by dsimp [budget,q,m,s,inputScale,p,budgetScale,g]; ring
  have dg : 16≤g := by
    have a := prod_le_prod' (s:=univ) (fun (i : Fin d) _ => (show 3≤p i by have := basePrime_large hd i; dsimp [p]; omega))
    simp only [prod_const,card_univ,Fintype.card_fin] at a
    exact (show 16≤3^3 by decide).trans ((Nat.pow_le_pow_right (by decide) hd).trans a)
  have rawBound : (raw:ℝ)≤900*Real.log g*q := by
    dsimp [raw]; rw [emittedVectors_length,←bu]
    have h := (preprocess_spec p dg).1
    change ((preprocess p).card:ℝ)≤900*(g:ℝ)^3*Real.log g at h
    change (((preprocess p).card*(2*s*g^8):ℕ):ℝ)≤_
    simp only [budget,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0≤2*(s:ℝ)*(g:ℝ)^8)]
  have attempt : ((d:ℝ)+1)*raw≤43*((b:ℝ)+1+D) := by
    have total := translated_work_bound hd b
    change ((d:ℝ)+1)*_*(q:ℝ)≤43*((b:ℝ)+1+D) at total
    nlinarith only [total,mul_le_mul_of_nonneg_left rawBound (by positivity : 0≤(d:ℝ)+1)]
  have length : (vs.length:ℝ)≤43*((b:ℝ)+1+D) := by
    have cnt := preparedVectors_length p (basePrime_prime d) s dg
    change (vs.length:ℝ)≤_*budget g s at cnt
    rw [bu] at cnt
    exact cnt.trans (translated_work_bound hd b)
  have slab := slab_arithmetic_bound (vectorTag (by omega : 0<d)) (expandVector (by omega : 0<d)) d b vs
  have gen := algorithm_work hd hb
  have d3 : (3:ℝ)≤d := by exact_mod_cast hd
  have b1 : (1:ℝ)≤b := by exact_mod_cast hb
  have power : (d:ℝ)*D≤(d:ℝ)^(187*d) := by
    dsimp [D]; rw [←pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have db : (d:ℝ)≤d*b := by linarith [mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg d)]
  have scaled := mul_le_mul_of_nonneg_left attempt (show 0≤12*(d:ℝ)+4 by positivity)
  have sized := mul_le_mul_of_nonneg_left length (show 0≤(d:ℝ)+24 by positivity)
  have weak : D≤(d:ℝ)*D := by
    calc _ = 1*D := (one_mul _).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by dsimp [D]; positivity)
  have one : (1:ℝ)≤d*b := by linarith
  have bsmall : (b:ℝ)≤d*b := by
    linarith [mul_le_mul_of_nonneg_right (show (1:ℝ)≤d by linarith) (Nat.cast_nonneg (α:=ℝ) b)]
  dsimp only at gen slab ⊢
  change (preprocessingProbes p:ℝ)+((d:ℝ)+1)*coordinateVisits p (basePrime_prime d) s≤_ at gen
  change (preprocessingProbes p:ℝ)+((d:ℝ)+1)*coordinateVisits p (basePrime_prime d) s+
    (12*d+4)*((d:ℝ)+1)*raw+_ ≤ _
  have slabR := (Nat.cast_le (α:=ℝ)).mpr slab
  apply (add_le_add_right slabR _).trans
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  nlinarith only [gen,scaled,sized,power,weak,db,bsmall,one]

end EmptyBoxes
