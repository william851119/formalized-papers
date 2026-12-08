import EvenDegeneracy.Random.Law
import CliquePowers.EntropyBits

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {Ω X Z : Type*} [Fintype Ω] [Fintype X] [Fintype Z]

/-- Independence of two finite observations, expressed in terms of their joint law. -/
def Independent (P : Law Ω) (f : Ω→X) (g : Ω→Z) : Prop :=
  push P (fun o=>(f o,g o)) = independentPair (push P f) (push P g)

theorem independent_mass (P : Law Ω) (f : Ω→X) (g : Ω→Z) (ind : Independent P f g) (x : X) (z : Z) :
    prob P (fun o=>f o=x ∧ g o=z)=(push P f).mass x*(push P g).mass z := by
  have eq := congrArg (fun Q : Law (X×Z)=>Q.mass (x,z)) ind
  simpa only [prob_push,Prod.mk.injEq,independentPair] using eq

theorem independent_map_right {Y : Type*} [Fintype Y] (P : Law Ω)
    (f : Ω→X) (g : Ω→Z) (ind : Independent P f g) (h : Z→Y) :
    Independent P f (h ∘ g) := by
  change push P ((fun a : X×Z=>(a.1,h a.2)) ∘ fun o=>(f o,g o)) = _
  rw [←push_comp,ind,←push_comp]
  apply Law.ext_mass
  rintro ⟨x,y⟩
  simp only [push_mass,independentPair,Fintype.sum_prod_type,Prod.mk.injEq]
  simp [ite_and]
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases eq : h z=y <;> simp [eq]

theorem prob_sum_fibers (P : Law Ω) (f : Ω→X) (E : Ω→Prop) :
    prob P E=∑x, prob P (fun o=>f o=x ∧ E o) := by
  simp only [prob]
  rw [sum_comm (s:=(univ : Finset X))]
  apply sum_congr rfl
  intro o _
  by_cases h : E o <;> simp [h]

theorem bounds_average (P : Law X) (g : X→ℝ) {a b : ℝ} (bounds : ∀x,a≤g x ∧ g x≤b) :
    a≤∑x,P.mass x*g x ∧ ∑x,P.mass x*g x≤b := by
  have avg (w : ℝ) : (∑x,P.mass x*w)=w := by rw [←sum_mul,P.total,one_mul]
  exact ⟨(avg a).symm.trans_le (sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (bounds x).1 (P.nonneg x))),
    (sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (bounds x).2 (P.nonneg x))).trans_eq (avg b)⟩

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Vector (I : Type*) := I→Bit

theorem translated_fiber (P : Law Ω) (f : Ω→X) (z : Ω→Vector I) (ind : Independent P f z)
    (shift : X→Vector I) (y : Vector I) (x : X) :
    prob P (fun o=>f o=x ∧ shift (f o)+z o=y) =
      (push P f).mass x*(push P z).mass (y-shift x) := by
  rw [←independent_mass P f z ind x (y-shift x)]
  congr 1
  funext o
  apply propext
  by_cases h : f o=x
  · simp only [h,true_and,eq_sub_iff_add_eq,add_comm (z o)]
  · simp [h]

/-- Part (1) of Lemma 3.13. An independent shift preserves the pointwise uniformity bound. -/
theorem lemma3_13_uniform (P : Law Ω) (f : Ω→X) (z : Ω→Vector I) (ind : Independent P f z)
    (shift : X→Vector I) {ε : ℝ} (unif : UniformBits ε (push P z)) :
    UniformBits ε (push P (fun o=>shift (f o)+z o)) := by
  intro y
  rw [prob_push,prob_sum_fibers P f]
  simp only [translated_fiber P f z ind shift y]
  exact bounds_average (push P f) _ (fun x=>unif (y-shift x))

private theorem ratio_mul {ε C a b : ℝ} (small : ε<1/2) (cp : 0<C)
    (aHi : a≤(1-ε)⁻¹/C) (bLo : (1-ε)/C ≤ b) : (1-2*ε)*a ≤ b := by
  have ep : 0<1-ε := by linarith
  have factor : 0≤1-2*ε := by linarith
  refine (mul_le_mul_of_nonneg_left aHi factor).trans (le_trans ?_ bLo)
  rw [←mul_div_assoc,div_le_div_iff_of_pos_right cp,←div_eq_mul_inv,div_le_iff₀ ep]
  nlinarith [sq_nonneg ε]

/-- Part (2) of Lemma 3.13. Conditioning on the noisy observation perturbs the first block by at most 2ε. -/
theorem lemma3_13_affected (P : Law Ω) (f : Ω→X) (z : Ω→Vector I) (ind : Independent P f z)
    (shift : X→Vector I) {ε : ℝ} (small : ε<1/2) (unif : UniformBits ε (push P z)) (y : Vector I)
    (live : 0<prob P (fun o=>shift (f o)+z o=y)) :
    Affected (2*ε) P f (fun o=>shift (f o)+z o=y) live := by
  have bound := lemma3_13_uniform P f z ind shift unif y
  rw [prob_push] at bound
  apply close_of_mul_bounds (by linarith)
  · intro x
    rw [prob_push (condition P _ live),prob_condition,translated_fiber P f z ind shift y x,le_div_iff₀ live]
    calc
      _ = (push P f).mass x*((1-2*ε)*prob P (fun o=>shift (f o)+z o=y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ratio_mul small (by positivity) bound.2 (unif _).1) ((push P f).nonneg x)
  · intro x
    rw [prob_push,prob_condition,translated_fiber P f z ind shift y x,←mul_div_assoc,div_le_iff₀ live]
    calc
      _ = (push P f).mass x*((1-2*ε)*(push P z).mass (y-shift x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ratio_mul small (by positivity) (unif _).2 bound.1) ((push P f).nonneg x)

end
end EvenDegeneracy.Random
