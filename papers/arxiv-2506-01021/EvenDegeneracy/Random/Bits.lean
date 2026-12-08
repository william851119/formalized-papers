import EvenDegeneracy.Random.Law
import Mathlib.Tactic.FinCases

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy Real
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def bitMass (p : ℝ) (b : Bit) := if b=0 then 1-p else p

theorem bit_sum (f : Bit → ℝ) : (∑ b,f b) = f 0+f 1 := Fin.sum_univ_two _

theorem bitMass_sum (p : ℝ) : ∑b,bitMass p b=1 := by rw [bit_sum]; simp [bitMass]

def iidBits (p : ℝ) (hp : 0≤p) (hq : p≤1) (I : Type*) [Fintype I] [DecidableEq I] : Law (I → Bit) where
  mass x := ∏i,bitMass p (x i)
  nonneg x := prod_nonneg (fun i _=>by dsimp [bitMass]; split <;> first | exact sub_nonneg.mpr hq | exact hp)
  total := by rw [←Fintype.prod_sum]; simp [bitMass_sum]

def character (b : Bit) : ℝ := if b=0 then 1 else -1

theorem bit_cases (a : Bit) : a=0 ∨ a=1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem character_add (a b : Bit) : character (a+b)=character a*character b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp only [show (1:Bit)+1=0 from rfl,zero_add,add_zero] <;> norm_num [character]

omit [Fintype I] in
theorem character_sum (S : Finset I) (x : I → Bit) : character (∑ i∈S,x i)=∏ i∈S,character (x i) := by
  induction S using Finset.induction_on with
  | empty => simp [character]
  | insert i S hi ih => simp only [sum_insert hi,prod_insert hi,character_add,ih]

theorem character_indicator (a b : Bit) : (if a=b then (1:ℝ) else 0)=(1+character a*character b)/2 := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;> norm_num [character]

theorem parity_bias (p : ℝ) (hp : 0≤p) (hq : p≤1) (S : Finset I) :
    (∑x, (iidBits p hp hq I).mass x * character (∑i∈S,x i)) = (1-2*p)^S.card := by
  have sign (x : I→Bit) : character (∑ i∈S,x i) = ∏i,if i∈S then character (x i) else 1 := by
    simp [character_sum,prod_ite_mem]
  have localSum (i : I) : (∑b,bitMass p b * (if i∈S then character b else 1)) = if i∈S then 1-2*p else 1 := by
    by_cases h : i∈S
    · rw [bit_sum]
      simp [h,character,bitMass]
      ring
    · simp [h,bitMass_sum]
  simp only [iidBits,sign,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i : I) (b : Bit)=>bitMass p b * (if i∈S then character b else 1))]
  simp only [localSum,prod_ite_mem,univ_inter,prod_const]

theorem parity_mass (p : ℝ) (hp : 0≤p) (hq : p≤1) (S : Finset I) (b : Bit) :
    prob (iidBits p hp hq I) (fun x=>(∑i∈S,x i)=b)=(1+character b*(1-2*p)^S.card)/2 := by
  let P := iidBits p hp hq I
  have term (x : I→Bit) : (if (∑i∈S,x i)=b then P.mass x else 0) =
      (P.mass x + character b*(P.mass x * character (∑i∈S,x i)))/2 := by
    have id := congrArg (P.mass x * ·) (character_indicator (∑i∈S,x i) b)
    simp only [mul_ite,mul_one,mul_zero] at id
    rw [id]
    ring
  unfold prob
  calc
    _ = ∑x, (P.mass x + character b*(P.mass x * character (∑i∈S,x i)))/2 := by
      apply sum_congr rfl
      intro x _
      by_cases eq : (∑i∈S,x i)=b <;> simpa [eq,P] using term x
    _ = _ := by simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib,←mul_sum,P.total,P,parity_bias]

def pStar (p : ℝ) := min p (1-p)

theorem abs_bias_le (p : ℝ) (n : ℕ) :
    |(1-2*p)^n| ≤ exp (-2*n*pStar p) := by
  have eq : |1-2*p|=1-2*pStar p := by
    by_cases half : p≤1-p
    · rw [pStar,min_eq_left half,abs_of_nonneg (by linarith)]
    · rw [pStar,min_eq_right (le_of_not_ge half),abs_of_nonpos (by linarith)]; ring
  rw [abs_pow,eq]
  calc
    _ ≤ (exp (-2*pStar p))^n := pow_le_pow_left₀ (eq ▸ abs_nonneg _) (by linarith [add_one_le_exp (-2*pStar p)]) n
    _ = _ := by rw [←exp_nat_mul]; congr 1; ring

/-- The two pointwise bounds from Lemma 3.7, before replacing 1+ε by its reciprocal bound. -/
theorem lemma3_7_bounds {p : ℝ} (hp : 0≤p) (hq : p≤1) (S : Finset I) (b : Bit) :
    (1-exp (-2*S.card*pStar p))/2 ≤ prob (iidBits p hp hq I) (fun x=>(∑ i∈S,x i)=b) ∧
    prob (iidBits p hp hq I) (fun x=>(∑ i∈S,x i)=b) ≤ (1+exp (-2*S.card*pStar p))/2 := by
  rw [parity_mass]
  have bounds := abs_le.mp (abs_bias_le p S.card)
  by_cases h : b=0 <;> simp only [character,h,if_true,if_false,one_mul,neg_one_mul] <;> constructor <;> linarith

end
end EvenDegeneracy.Random
