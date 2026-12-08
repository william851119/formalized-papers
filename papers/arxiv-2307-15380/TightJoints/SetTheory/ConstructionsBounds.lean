import TightJoints.SetTheory.Constructions
import TightJoints.SetTheory.ConstructionsProduct
import TightJoints.SetTheory.BlowupRatio
import Mathlib.Analysis.SpecificLimits.Basic

namespace TightJoints.SetTheory
open Finset Real Filter
open scoped Classical Topology
noncomputable section

theorem two_K4_lower {C : ℝ} (bound : Admissible (r:=1) (fun _ => 2) (fun _=>3) C) :
    Real.sqrt (2/7) ≤ C := by
  have h := bound.2 _ _ _ two_K4_system
  norm_num [order,faceProduct,KKEntropy.Questions.question5_1_example.2.1,planesBase,jointsBase,Nat.choose] at h
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) bound.1).mp
  rw [Real.sq_sqrt (by norm_num)]
  linarith only [h]

/-- The positive-copy examples have unbounded size and a fixed ratio strictly
above the conjectured leading coefficient of [21]. -/
theorem two_K4_refutes_asymptotic :
    Tendsto (fun n : ℕ => (blowup n planesBase).card) atTop atTop ∧
    ∀ ε : ℕ→ℝ, Tendsto ε atTop (𝓝 0) →
      ∀ᶠ n in atTop, (Real.sqrt 2/3+ε n)*((blowup n planesBase).card:ℝ)^(3/2:ℝ)
        < ((blowup n jointsBase).card:ℝ) := by
  constructor
  · apply tendsto_atTop_mono' (f₁:=id) atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [(two_K4_blowup n).2.2]
    change n ≤ 14*n^4
    have high := Nat.le_self_pow (by decide : 4≠0) n
    omega
  · intro ε lim
    have cv : Tendsto (fun n => Real.sqrt 2/3+ε n) atTop (𝓝 (Real.sqrt 2/3)) := by simpa using lim.const_add (Real.sqrt 2/3)
    filter_upwards [cv.eventually_lt_const two_K4_strict,eventually_ge_atTop 1] with n lt hn
    have den : 0<((blowup n planesBase).card:ℝ)^(3/2:ℝ) := by
      rw [(two_K4_blowup n).2.2]
      positivity
    rw [←two_K4_ratio (n:=n) hn] at lt
    exact (lt_div_iff₀ den).mp lt

namespace K4

theorem colored_blowup (k n : ℕ) :
    JointSystem (r:=3) (fun _=>k) (fun _=>1) 0 (blowup n (joints k)) (fun c => blowup n (flats k c)) ∧
    (blowup n (joints k)).card=4^k*n^(3*k) ∧
    ∀c,(blowup n (flats k c)).card=2^k*n^(2*k) :=
  ⟨blowup_system (colored_system k) n,by rw [blowup_card _ (fun _ => joints_uniform),joints_card],
    fun c => by rw [blowup_card _ (fun _ => flats_uniform),flats_card]⟩

theorem uncolored_blowup {k : ℕ} (hk : 0<k) (n : ℕ) :
    JointSystem (r:=1) (fun _=>k) (fun _=>3) 0 (blowup n (joints k)) (fun _ => blowup n (allFlats k)) ∧
    (blowup n (joints k)).card=4^k*n^(3*k) ∧ (blowup n (allFlats k)).card=3*2^k*n^(2*k) := by
  refine ⟨blowup_system (uncolored_system k) n,(colored_blowup k n).2.1,?_⟩
  rw [blowup_card _ (k:=2*k),allFlats_card hk]
  intro S mem
  obtain ⟨c,_,h⟩ := mem_biUnion.mp mem
  exact flats_uniform h

theorem count_ratio (k : ℕ) : ((4:ℝ)^k)^2=2^k*((2:ℝ)^k)^3 := by
  rw [show (4:ℝ)=2^2 by norm_num,pow_right_comm]
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add]
  congr 1
  ring

theorem colored_lower (k : ℕ) {C : ℝ} (bound : Admissible (r:=3) (fun _ => k) (fun _=>1) C) :
    (2:ℝ)^((k:ℝ)/2) ≤ C := by
  have h := bound.2 _ _ _ (colored_system k)
  norm_num [order,faceProduct,joints_card,flats_card,Fin.prod_univ_three] at h
  apply (sq_le_sq₀ (by positivity) bound.1).mp
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),show (k:ℝ)/2*(2:ℕ)=k by push_cast; ring,Real.rpow_natCast]
  apply (mul_le_mul_iff_left₀ (by positivity : 0<((2:ℝ)^k)^3)).mp
  calc (2:ℝ)^k*((2:ℝ)^k)^3 = ((4:ℝ)^k)^2 := (count_ratio k).symm
       _ ≤ _ := by linarith only [h]

theorem uncolored_lower {k : ℕ} (hk : 0<k) {C : ℝ} (bound : Admissible (r:=1) (fun _ => k) (fun _=>3) C) :
    (2:ℝ)^((k:ℝ)/2)/(3*Real.sqrt 3) ≤ C := by
  have h := bound.2 _ _ _ (uncolored_system k)
  norm_num [order,faceProduct,joints_card,allFlats_card hk] at h
  apply (div_le_iff₀ (by positivity : 0<(3:ℝ)*Real.sqrt 3)).mpr
  apply (sq_le_sq₀ (by positivity) (mul_nonneg bound.1 (by positivity))).mp
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),show (k:ℝ)/2*(2:ℕ)=k by push_cast; ring,Real.rpow_natCast]
  simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  apply (mul_le_mul_iff_left₀ (by positivity : 0<((2:ℝ)^k)^3)).mp
  rw [←count_ratio]
  nlinarith only [h]

end K4
end
end TightJoints.SetTheory
