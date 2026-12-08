import EvenDegeneracy.Random.Unbalanced

namespace EvenDegeneracy.Random.Bipartite
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {n m : ℕ}

private theorem relative_joint {a b ε D T R J : ℝ} (hp : 0<D) (ht : 1≤T) (ha : 0≤a)
    (hb : 0≤b) (small : ε<1) (budget : a+b*T≤ε) (rl : (1-a)/D≤R) (ru : R≤(1-a)⁻¹/D)
    (jl : R*((1-b)/T)≤J) (ju : J≤R*(1/T+b)) :
    (1-ε)*(1/(D*T))≤J ∧ (1-ε)*J≤1/(D*T) := by
  have tp : 0<T := by linarith
  have bt : 0≤b*T := mul_nonneg hb tp.le
  have bsmall : b≤b*T := by nlinarith [mul_nonneg hb (sub_nonneg.mpr ht)]
  have ap : 0<1-a := by linarith
  have ep : 0≤ε := by linarith
  have pos : 0≤(1-b)/T := div_nonneg (by linarith) tp.le
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right rl pos).trans jl)
    calc
      _ = (1-ε)/(D*T) := by ring
      _ ≤ ((1-a)*(1-b))/(D*T) := div_le_div_of_nonneg_right (by nlinarith [mul_nonneg ha hb]) (mul_pos hp tp).le
      _ = _ := by ring
  · have coeff : (1-ε)*(1+b*T)≤1-a := by nlinarith [mul_nonneg ep bt]
    have rp : 0≤R := (div_nonneg ap.le hp.le).trans rl
    have Rupper : (1-a)*R≤1/D := by
      refine (mul_le_mul_of_nonneg_left ru ap.le).trans_eq ?_
      field_simp
    calc
      (1-ε)*J ≤ (1-ε)*(R*(1/T+b)) := mul_le_mul_of_nonneg_left ju (by linarith)
      _ = ((1-ε)*(1+b*T))*R/T := by field_simp
      _ ≤ ((1-a)*R)/T := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right coeff rp) tp.le
      _ ≤ (1/D)/T := div_le_div_of_nonneg_right Rupper tp.le
      _ = _ := by ring

theorem unbalanced_finite {p ε : ℝ} (hp : 0≤p) (hq : p≤1) (n m : ℕ) (side : Fin n→ℕ)
    (half : ∀i : Fin m,(n:ℝ)/3≤((univ.filter (fun a=>side a=i.val%2)).card:ℝ))
    (mask : (n:ℝ)*exp (-2*((m+1-2:ℕ):ℝ)*pStar p) ≤ 1/4)
    (budget : (n:ℝ)*exp (-2*(m+1)*pStar p) + (2*(m+1)*exp (-(n:ℝ)*pStar p/3)) * 2^m ≤ ε)
    (small : ε<1) :
    FixParityUniform ε (push (iidBits p hp hq (Fin n × Fin (m+1))) degreeVector) 0 := by
  let P := iidBits p hp hq (Fin n × Fin (m+1))
  let a := (n:ℝ)*exp (-2*(m+1)*pStar p)
  let b := 2*(m+1)*exp (-(n:ℝ)*pStar p/3)
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have bd : a+b*2^m≤ε := budget
  have asmall : a<1 := by linarith [show 0≤b*2^m by positivity]
  have sm : (n:ℝ)*exp (-2*((m+1:ℕ):ℝ)*pStar p)<1 := by push_cast; exact asmall
  let Q := push P degreeVector
  have eq (y : Fin n ⊕ Fin (m+1)→Bit) :
      Q.mass y = prob P (fun x=>rows x=y ∘ Sum.inl ∧ cols x=y ∘ Sum.inr) := by
    rw [show Q=push P degreeVector from rfl,prob_push]
    congr 1
    funext x
    exact propext ⟨fun h=>⟨congrArg (· ∘ Sum.inl) h,congrArg (· ∘ Sum.inr) h⟩,
      fun ⟨hr,hc⟩=>funext (fun j=>by cases j with | inl a => exact congrFun hr a | inr b => exact congrFun hc b)⟩
  have zero (x : Graph n (m+1)) : ∑i,degreeVector x i=0 := by
    rw [Fintype.sum_sum_type]
    change (∑a,rows x a)+(∑i,cols x i)=0
    rw [total_parity]
    rcases bit_cases (∑i,cols x i) with h|h <;> rw [h] <;> rfl
  apply fixed_of_mass_bounds ε small
  · intro y bad
    rw [prob_push]
    have no (x : Graph n (m+1)) : degreeVector x≠y := fun h=>bad (h ▸ zero x)
    simp only [prob,no,if_false,sum_const_zero]
  · intro y parity
    let s := y ∘ Sum.inl
    let t := y ∘ Sum.inr
    have par : (∑i,t i)=∑j,s j := by
      rw [Fintype.sum_sum_type] at parity
      change (∑j,s j)+(∑i,t i)=0 at parity
      rcases bit_cases (∑i,t i) with b|b <;> rcases bit_cases (∑j,s j) with a|a <;> simp_all
    have ro := rows_uniform hp hq n (m+1) sm s
    rw [prob_push] at ro
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at ro
    have live : 0<prob P (fun x=>rows x=s) := (div_pos (sub_pos.mpr asmall) (by positivity)).trans_le ro.1
    have bad := claim3_18 hp hq side half mask s live
    have joint := joint_sandwich hp hq side s t par live bad
    have norm : (2:ℝ)/2^Fintype.card (Fin n ⊕ Fin (m+1))=1/(2^n*2^m) := by
      simp only [Fintype.card_sum,Fintype.card_fin,pow_add,pow_succ]; ring
    rw [norm,eq]
    exact relative_joint (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) ha hb small bd ro.1 ro.2 joint.1 joint.2

end
end EvenDegeneracy.Random.Bipartite
