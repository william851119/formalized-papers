import EmptyBoxes.Rescaled
import EmptyBoxes.PrimeBases
import EmptyBoxes.Slabs
import EmptyBoxes.BudgetScale

namespace EmptyBoxes
open Finset
open scoped Classical
noncomputable section

theorem prime_product_log {d : ℕ} (hd : 3≤d) :
    Real.log ((∏ i,basePrime d i:ℕ):ℝ)≤3*d*Real.log d := by
  rw [Nat.cast_prod,Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (basePrime_prime d i).ne_zero)]
  have term (i : Fin d) : Real.log (basePrime d i)≤3*Real.log d := by
    have realCap : (basePrime d i:ℝ)≤(d:ℝ)^3 := by exact_mod_cast basePrime_le_cube hd i
    simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast (basePrime_prime d i).pos) realCap
  have total := sum_le_sum (s:=univ) (fun i _ => term i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  linarith

/-- The first-stage input restricted to the primes used in Theorem 2. -/
def FirstStageAt (d q : ℕ) : Prop :=
  ∃ P : Finset (Point d), (∀ x∈P,inCube x) ∧
    (P.card:ℝ)≤900*Real.log ((∏ i,basePrime d i:ℕ):ℝ)*q ∧
    ∀ G : GoodPair (basePrime d) q, ∃ x∈P,G.Mem x

/-- The second stage followed by one application of the slab inequality.
The integer parameter is chosen at a multiple of 2γ¹¹ and absorbs the
rounding cost while keeping the number of points linear in the budget. -/
theorem upper_slab_construction {d : ℕ} (hd : 3≤d)
    (stage : ∀ q : ℕ, 0<q → 2*(∏ i,basePrime d i)^11∣q → FirstStageAt d q)
    (b : ℕ) :
    ∃ T : Finset (Point d), T.card≤b ∧ (∀ x∈T,inCube x) ∧
      dispersion T≤6000*d*(d+1)*Real.log d/((b:ℝ)+1) := by
  let γ := ∏ i,basePrime d i
  let m := 2*γ^11
  let q := budgetScale d m b
  have gp : 0<γ := prod_pos (fun i _ => (basePrime_prime d i).pos)
  have mp : 0<m := by dsimp [m]; positivity
  obtain ⟨qp,div,qlarge,_⟩ := budgetScale_bounds (b:=b) (by omega : 0<d) mp
  have qr : (0:ℝ)<q := by exact_mod_cast qp
  have br : (0:ℝ)<b+1 := by positivity
  have dr : (3:ℝ)≤d := by exact_mod_cast hd
  obtain ⟨P,_,points,hits⟩ := stage q qp div
  obtain ⟨S,card,unit,small⟩ := second_stage (by omega) qp (basePrime d)
    (basePrime_prime d) (basePrime_large hd) P hits
  let A := 2700*(d:ℝ)*(d+1)*Real.log d
  have pbound : (P.card:ℝ)≤2700*d*Real.log d*q := by
    nlinarith only [points,mul_le_mul_of_nonneg_right (prime_product_log hd) qr.le]
  have bound : (S.card:ℝ)≤A*q := by
    have card' : (S.card:ℝ)≤((d:ℝ)+1)*P.card := by exact_mod_cast card
    dsimp [A]
    nlinarith only [card',mul_le_mul_of_nonneg_left pbound (by positivity : 0≤(d:ℝ)+1)]
  let k := S.card/(b+1)+1
  have kp : 0<k := Nat.succ_pos _
  have budget : S.card<k*(b+1) := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ _ (Nat.succ_pos _)
  have rounding : (k:ℝ)*((b:ℝ)+1)≤S.card+((b:ℝ)+1) := by
    exact_mod_cast (show k*(b+1)≤S.card+(b+1) by
      dsimp [k]; rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self S.card (b+1)) _)
  obtain ⟨T,size,cube,thin⟩ := extract_slab (by omega) kp S unit budget
  refine ⟨T,size,cube,(le_div_iff₀ br).mpr ?_⟩
  have kt := thin.trans (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg k))
  have h := mul_le_mul_of_nonneg_right kt br.le
  have eq : (k:ℝ)*(2/(q:ℝ))*((b:ℝ)+1)=2*(k*((b:ℝ)+1))/q := by ring
  rw [eq] at h
  let E := 300*(d:ℝ)*(d+1)*Real.log d
  have qsize : (b:ℝ)+1≤E*q := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (budgetFactor_bounds hd).1 qr.le)
    change (b:ℝ)+1≤(budgetFactor d:ℝ)*(q:ℝ)
    exact_mod_cast qlarge
  have loss : 2*(k*((b:ℝ)+1))/q≤2*A+2*E := (div_le_iff₀ qr).mpr (by nlinarith)
  apply (h.trans loss).trans
  dsimp [A,E]
  linarith

/-- Theorem 2 from the first-stage construction. -/
theorem theorem2_of_first_stage {d n : ℕ} (hd : 3≤d) (hn : 0<n)
    (stage : ∀ q : ℕ, 0<q → 2*(∏ i,basePrime d i)^11∣q → FirstStageAt d q) :
    ∃ T : Finset (Point d), T.card≤n ∧ (∀ x∈T,inCube x) ∧
      dispersion T≤8000*(d:ℝ)^2*Real.log d/n := by
  obtain ⟨T,size,cube,cap⟩ := upper_slab_construction hd stage n
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have dr : (3:ℝ)≤d := by exact_mod_cast hd
  have pos : 0≤Real.log d := Real.log_nonneg (by linarith)
  have const : 6000*(d:ℝ)*(d+1)≤8000*d^2 := by nlinarith [mul_nonneg (by linarith : 0≤(d:ℝ)-3) (by positivity : 0≤(d:ℝ))]
  refine ⟨T,size,cube,cap.trans ?_⟩
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right const pos) (by positivity)).trans
  exact div_le_div_of_nonneg_left (by positivity) nr (by linarith)

end
end EmptyBoxes
