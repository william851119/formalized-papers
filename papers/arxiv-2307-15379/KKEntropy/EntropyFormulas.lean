import KKEntropy.Preliminaries

namespace KKEntropy
open CliquePowers.Entropy Finset Real
noncomputable section
variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

/-- The finite sum for entropy in bits. Zero masses contribute zero. -/
theorem definition2_1 (P : Law X) :
    bits P = ∑ x, -(P.mass x * (log (P.mass x) / log 2)) := by
  simp only [bits,nats,term,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun x _ => by ring

/-- The exact support bound, including the equality case, in base two. -/
theorem proposition2_2 (P : Law X) :
    bits P ≤ log (support P).card / log 2 ∧
    (bits P = log (support P).card / log 2 ↔
      ∀ x∈support P, P.mass x=((support P).card:ℝ)⁻¹) := by
  have pos := log_pos (by norm_num : (1:ℝ)<2)
  simpa only [bits,div_le_div_iff_of_pos_right pos,div_left_inj' pos.ne'] using support_bound P

/-- Conditional entropy expressed in terms of joint and marginal masses. -/
theorem conditional_joint_sum (P : Law Ω) (x : Ω→X) (y : Ω→Y) :
    given P x y / log 2 = ∑ b, ∑ a,
      -((push P (fun w => (y w,x w))).mass (b,a) *
        (log ((push P (fun w => (y w,x w))).mass (b,a) / (push P y).mass b) / log 2)) := by
  rw [definition2_6]
  apply sum_congr rfl
  intro b _
  simp only [givenAt,div_eq_mul_inv,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  let J := push P (fun w => (y w,x w))
  let M := push P y
  change M.mass b * (term (J.mass (b,a) * (M.mass b)⁻¹) * (log 2)⁻¹) = _
  by_cases empty : M.mass b=0
  · simp [M,J] at empty ⊢
    simp [empty]
  · change _ = -(J.mass (b,a)*(log (J.mass (b,a)*(M.mass b)⁻¹)*(log 2)⁻¹))
    unfold term
    field_simp

/-- Chain rule with a distinct finite alphabet for each observation. -/
theorem proposition2_7_list {n : ℕ} {V : Fin n→Type*} [∀ i,Fintype (V i)]
    (P : Law Ω) (X : Ω→∀ i,V i) :
    bits (push P X) = ∑ i : Fin n,
      given P (fun a => X a i) (fun a => prefixVector (X a) i.val) / log 2 :=
  proposition6_general P X

end
end KKEntropy
