import VertexMinor.QuadraticExpansion

namespace VertexMinor
open Matrix Finset EvenDegeneracy.Random
open scoped Matrix Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => I→Bit

theorem bias_le_one {p : ℝ} (hp : 0≤p) (hq : p≤1) (f : V→Bit) : |bias p hp hq f|≤1 := by
  unfold bias
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ = ∑x,(iidBits p hp hq I).mass x := by
      apply sum_congr rfl
      intro x _
      rw [abs_mul,abs_of_nonneg ((iidBits p hp hq I).nonneg x)]
      rcases bit_cases (f x) with e|e <;> norm_num [character,e]
    _ ≤ 1 := (iidBits p hp hq I).total.le

private theorem low_bias {p : ℝ} (hp : 0≤p) (hq : p≤1) (half : p≤1/2) (t : ℕ)
    (f : V→Bit) (A : Matrix I I Bit) (pol : HasPolar f A) (big : 6*t≤A.rank) :
    |bias p hp hq f|≤(1-2*p^2)^t := by
  induction t generalizing f A with
  | zero => simpa using bias_le_one hp hq f
  | succ t ih =>
    obtain ⟨i,j,ne,entry⟩ := polar_pivot pol (by omega)
    let B := clearMatrix (clearMatrix A i) j
    let g (x : V) := f (clearTwo i j x)
    let u := slope A i j i
    let v := slope A i j j
    let c := constant f i
    let d := constant f j
    have gPol : HasPolar g B := hasPolar_clear (hasPolar_clear pol i) j
    have boundI := rank_clear A i
    have boundJ := rank_clear (clearMatrix A i) j
    change (clearMatrix A i).rank≤B.rank+2 at boundJ
    have size : 6*t≤B.rank := by omega
    have h0 := ih g B gPol size
    have h1 := ih _ B (polar_plus_affine gPol u c) size
    have h2 := ih _ B (polar_plus_affine gPol v d) size
    have h3 := ih _ _ (polar_plus_product gPol u v c d) (by have := rank_perturb B u v; omega)
    let C := (1-2*p^2)^t
    have pos : 0≤1-2*p := by linarith
    have p1 : 0≤p*(1-2*p) := mul_nonneg hp pos
    have p2 : 0≤2*p^2 := by positivity
    rw [pivot_bias hp hq pol i j ne entry]
    change |(1-2*p)*bias p hp hq g + p*(1-2*p)*bias p hp hq (fun x=>g x+affineBit u c x) +
      p*(1-2*p)*bias p hp hq (fun x=>g x+affineBit v d x) +
        2*p^2*bias p hp hq (fun x=>g x+affineBit u c x*affineBit v d x)|≤_
    calc
      _ ≤ (1-2*p)*C + p*(1-2*p)*C + p*(1-2*p)*C + 2*p^2*C := by
        apply (abs_add_le ..).trans
        apply add_le_add
        · apply (abs_add_le ..).trans
          apply add_le_add
          · apply (abs_add_le ..).trans
            apply add_le_add
            · rw [abs_mul,abs_of_nonneg pos]; exact mul_le_mul_of_nonneg_left h0 pos
            · rw [abs_mul,abs_of_nonneg p1]; exact mul_le_mul_of_nonneg_left h1 p1
          · rw [abs_mul,abs_of_nonneg p1]; exact mul_le_mul_of_nonneg_left h2 p1
        · rw [abs_mul,abs_of_nonneg p2]; exact mul_le_mul_of_nonneg_left h3 p2
      _ = _ := by rw [pow_succ]; dsimp only [C]; ring

private theorem reverse_bias {p : ℝ} (hp : 0≤p) (hq : p≤1) (f : V→Bit) :
    bias p hp hq f = bias (1-p) (by linarith) (by linarith) (fun x=>f (x+fun _=>1)) := by
  let e := Equiv.addRight (fun _ : I=>(1:Bit))
  unfold bias
  rw [←Equiv.sum_comp e (fun x=>(iidBits p hp hq I).mass x*character (f x))]
  apply sum_congr rfl
  intro x _
  change (∏i,bitMass p (x i+1))*_=_
  congr 1
  apply prod_congr rfl
  intro i _
  rcases bit_cases (x i) with h|h <;> simp [h,bitMass,show (1:Bit)+1=0 by decide]

/-- Lemma 2.1. The argument inducts on the requested rank threshold 6t,
so the four residual polynomials only need a lower bound on their ranks. -/
theorem lemma2_1 {p : ℝ} (hp : 0≤p) (hq : p≤1) (f : V→Bit) (A : Matrix I I Bit)
    (pol : HasPolar f A) : |bias p hp hq f|≤(1-2*(pStar p)^2)^(A.rank/6) := by
  by_cases h : p≤1/2
  · rw [pStar,min_eq_left (by linarith)]
    exact low_bias hp hq h _ f A pol (by omega)
  · rw [pStar,min_eq_right (by linarith),reverse_bias hp hq]
    exact low_bias (by linarith) (by linarith) (by linarith) _ _ A (polar_translate pol _) (by omega)

end
end VertexMinor
