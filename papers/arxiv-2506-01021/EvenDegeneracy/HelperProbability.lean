import EvenDegeneracy.PairedSides
import EvenDegeneracy.Random.Failure

namespace EvenDegeneracy.Random
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]

/-- A candidate fails the helper test if its parity is odd or the tested edge is absent. -/
def NoHelper (parities edges : I → Bit) := ∀ i, parities i≠0 ∨ edges i=0

private theorem iid_box (p : ℝ) (hp : 0≤p) (hq : p≤1) (E : I → Bit → Prop) :
    prob (iidBits p hp hq I) (fun x => ∀ i,E i (x i)) =
      ∏ i,∑ b : Bit,if E i b then bitMass p b else 0 := by
  classical
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  by_cases good : ∀ i,E i (x i)
  · simp [good,iidBits]
  · obtain ⟨i,fail⟩ := not_forall.mp good
    rw [if_neg good]
    exact (prod_eq_zero (mem_univ i) (if_neg fail)).symm

private theorem iid_no_helper (p : ℝ) (hp : 0≤p) (hq : p≤1) (v : I → Bit) :
    prob (iidBits p hp hq I) (NoHelper v) = ∏ i,if v i=0 then 1-p else 1 := by
  change prob (iidBits p hp hq I) (fun x : I → Bit => ∀ i,v i≠0 ∨ x i=0)=_
  rw [iid_box p hp hq (fun i b => v i≠0 ∨ b=0)]
  apply prod_congr rfl
  intro i _
  rw [bit_sum]
  by_cases h : v i=0 <;> simp [h,bitMass]

private theorem mean_no_helper (p : ℝ) (hp : 0≤p) (hq : p≤1) :
    (∑ v : I → Bit, (fair I).mass v*prob (iidBits p hp hq I) (NoHelper v)) =
      (1-p/2)^Fintype.card I := by
  have single (z : Bit) : bitMass (1/2) z=(1/2:ℝ) := by unfold bitMass; split <;> norm_num
  simp only [iid_no_helper]
  simp only [fair,iidBits,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (_ : I) (b : Bit) => bitMass (1/2) b*(if b=0 then 1-p else 1))]
  simp only [bit_sum,single,if_true,one_ne_zero,if_false]
  rw [show (1/2:ℝ)*(1-p)+1/2*1=1-p/2 by ring]
  simp

/-- Claim 4.10. First condition on the set of even candidates, then test
their incident edges. Summing over the candidate parities gives the factor
(1−p/2) per candidate for the two independent comparison laws. -/
theorem helper_failure_bound (P : Law Ω) (parities edges : Ω → I → Bit) {p ε δ : ℝ}
    (hp : 0≤p) (hq : p≤1) (small : ε<1) (small' : δ<1)
    (unif : UniformBits ε (push P parities))
    (fresh : ∀ v, ∀ live : 0<prob P (fun o => parities o=v),
      Close δ (push (condition P (fun o => parities o=v) live) edges) (iidBits p hp hq I)) :
    prob P (fun o => NoHelper (parities o) (edges o)) ≤
      ((1-ε)⁻¹*(1-δ)⁻¹)*(1-p/2)^Fintype.card I := by
  have cl := (uniform_iff_close_fair small _).mp unif
  let Q := iidBits p hp hq I
  rw [prob_sum_fibers P parities,←mean_no_helper (I:=I) p hp hq,mul_sum]
  apply sum_le_sum
  intro v _
  let E := fun o => parities o=v
  have cap := (close_masses (by linarith) cl v).2
  rw [prob_push] at cap
  have upper : prob P E ≤ (1-ε)⁻¹*(fair I).mass v := by
    rwa [←div_eq_inv_mul,le_div_iff₀ (by linarith),mul_comm]
  have replace : (fun o => parities o=v ∧ NoHelper (parities o) (edges o)) =
      (fun o => NoHelper v (edges o) ∧ E o) := by
    funext o
    by_cases h : parities o=v <;> simp [h,E]
  rw [replace]
  rcases (prob_nonneg P E).eq_or_lt with dead | live
  · have z := prob_mono P (fun o => NoHelper v (edges o) ∧ E o) E (fun _ => And.right)
    rw [←dead] at z
    exact z.trans (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith)))
      (mul_nonneg ((fair I).nonneg v) (prob_nonneg _ _)))
  · have h := (event_bounds _ _ (fresh v live) (NoHelper v)).2
    rw [prob_after_push,prob_condition,div_le_iff₀ live] at h
    apply h.trans
    have coeff : 0≤(1-δ)⁻¹*prob Q (NoHelper v) := mul_nonneg (by positivity) (prob_nonneg ..)
    convert mul_le_mul_of_nonneg_left upper coeff using 1
    ring

end
end EvenDegeneracy.Random
