import TightJoints.SetTheory.ConstructionsConstants
import Mathlib.Data.Nat.Choose.Bounds

namespace TightJoints.SetTheory.K4
open Finset Real
open scoped Classical
noncomputable section

private theorem square_power (k : ℕ) : ((2:ℝ)^((k:ℝ)/2))^2=(2:ℝ)^k := by
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    show (k:ℝ)/2*(2:ℕ)=k by push_cast; ring,Real.rpow_natCast]

/-- The colored ratio in §7.3 for each positive number of copies. -/
theorem colored_ratio (k : ℕ) {n : ℕ} (hn : 0<n) :
    jointRatio (fun _ : Fin 3=>1) (blowup n (joints k)) (fun i=>blowup n (flats k i)) =
      (2:ℝ)^((k:ℝ)/2) := by
  rw [blowup_ratio (colored_system k) (by decide) (by intro i; simp [dimension]; omega) hn]
  have eq : faceProduct (fun _ : Fin 3 => 1) (flats k)=((2:ℝ)^k)^3 := by
    simp [faceProduct,flats_card]
  rw [jointRatio,eq,joints_card,Nat.cast_pow]
  change (4:ℝ)^k/(((2:ℝ)^k)^3)^((2:ℝ)⁻¹)=_
  rw [←one_div (2:ℝ),←Real.sqrt_eq_rpow]
  apply (div_eq_iff (by positivity)).mpr
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,square_power,Real.sq_sqrt (by positivity),count_ratio]

/-- The ratio after taking the union of the color classes. -/
theorem uncolored_ratio {k n : ℕ} (hk : 0<k) (hn : 0<n) :
    jointRatio (fun _ : Fin 1=>3) (blowup n (joints k)) (fun _=>blowup n (allFlats k)) =
      (2:ℝ)^((k:ℝ)/2)/(3*Real.sqrt 3) := by
  rw [blowup_ratio (uncolored_system k) (by decide) (by intro i; simp [dimension]; omega) hn]
  rw [jointRatio]
  simp only [joints_card,Nat.cast_pow,Nat.cast_ofNat,faceProduct,allFlats_card hk,
    Nat.cast_mul,Fin.prod_univ_one]
  change (4:ℝ)^k/((3*(2:ℝ)^k)^3)^((2:ℝ)⁻¹)=_
  rw [←one_div (2:ℝ),←Real.sqrt_eq_rpow]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3),square_power,
    Real.sq_sqrt (by positivity : (0:ℝ)≤(3*2^k)^3),count_ratio]
  ring

/-- Choosing the last two blocks in turn bounds the trinomial coefficient
by the product of the two binomial row sums. -/
theorem factorial_estimate (k : ℕ) : (3*k).factorial ≤ 32^k*k.factorial^3 := by
  have a := Nat.add_choose_mul_factorial_mul_factorial (k+k) k
  have b := Nat.add_choose_mul_factorial_mul_factorial k k
  calc
    (3*k).factorial = ((k+k+k).choose k * (k+k).choose k)*k.factorial^3 := by
      rw [show 3*k=k+k+k by omega,←a,←b]; ring
    _ ≤ (2^(k+k+k)*2^(k+k))*k.factorial^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _))
    _ = _ := by rw [←pow_add,show k+k+k+(k+k)=5*k by omega,pow_mul]; rfl

/-- The factorial upper constant quoted in §7.3 grows at most exponentially. -/
theorem exponential_envelope (k : ℕ) :
    Real.sqrt (((3*k).factorial:ℝ)/(k.factorial:ℝ)^3) ≤ (Real.sqrt 32)^k := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),pow_right_comm,Real.sq_sqrt (by norm_num : (0:ℝ)≤32)]
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast factorial_estimate k

end
end TightJoints.SetTheory.K4

namespace TightJoints.SetTheory
open Finset Real
noncomputable section

/-- The systems refuting the conjecture in [21] give actual planes in six
dimensions over every infinite field. The field points and the planes in
each realization are distinct within their respective families. -/
theorem two_K4_geometric (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    Nonempty (FlatModel K (fun _ : Fin 1 => 2) (fun _=>3) (blowup n jointsBase)
      (fun _=>blowup n planesBase)) ∧
      (blowup n jointsBase).card=28*n^6 ∧ (blowup n planesBase).card=14*n^4 := by
  obtain ⟨sys,joints,planes⟩ := two_K4_blowup n
  exact ⟨realize_infinite (K:=K) (by decide) (by decide) (by decide) sys,joints,planes⟩

theorem two_K4_constants
    (finite : ∃ C, GeometricAdmissible (r:=1) (fun _ => 2) (fun _=>3) C) :
    Real.sqrt (2/7) ≤ genericConstant (r:=1) (fun _ => 2) (fun _=>3) ∧
    genericConstant (r:=1) (fun _ => 2) (fun _=>3) ≤ geometricConstant (r:=1) (fun _ => 2) (fun _=>3) := by
  obtain ⟨C,h⟩ := finite
  have p := projected_of_geometric (by decide) (by decide) (by decide) h
  have chain := constant_chain (by decide) (by decide) (by decide) ⟨C,h⟩
  exact ⟨le_csInf ⟨C,admissible_of_projected p⟩ (fun _ hx => two_K4_lower hx),chain.1.trans chain.2⟩

theorem K4.colored_constants {k : ℕ} (hk : 0<k)
    (finite : ∃ C, GeometricAdmissible (r:=3) (fun _ => k) (fun _=>1) C) :
    (2:ℝ)^((k:ℝ)/2) ≤ genericConstant (r:=3) (fun _ => k) (fun _=>1) ∧
    genericConstant (r:=3) (fun _ => k) (fun _=>1) ≤ geometricConstant (r:=3) (fun _ => k) (fun _=>1) := by
  obtain ⟨C,h⟩ := finite
  have hd : 0<dimension (r:=3) (fun _ => k) (fun _ => 1) := by simp [dimension,hk]
  have p := projected_of_geometric hd (fun _ => hk) (by decide) h
  have chain := constant_chain hd (fun _ => hk) (by decide) ⟨C,h⟩
  exact ⟨le_csInf ⟨C,admissible_of_projected p⟩ (fun _ hx => colored_lower k hx),chain.1.trans chain.2⟩

theorem K4.uncolored_constants {k : ℕ} (hk : 0<k)
    (finite : ∃ C, GeometricAdmissible (r:=1) (fun _ => k) (fun _=>3) C) :
    (2:ℝ)^((k:ℝ)/2)/(3*Real.sqrt 3) ≤ genericConstant (r:=1) (fun _ => k) (fun _=>3) ∧
    genericConstant (r:=1) (fun _ => k) (fun _=>3) ≤ geometricConstant (r:=1) (fun _ => k) (fun _=>3) := by
  obtain ⟨C,h⟩ := finite
  have hd : 0<dimension (r:=1) (fun _ => k) (fun _ => 3) := by simp [dimension,hk]
  have p := projected_of_geometric hd (fun _ => hk) (by decide) h
  have chain := constant_chain hd (fun _ => hk) (by decide) ⟨C,h⟩
  exact ⟨le_csInf ⟨C,admissible_of_projected p⟩ (fun _ hx => uncolored_lower hk hx),chain.1.trans chain.2⟩

end
end TightJoints.SetTheory
