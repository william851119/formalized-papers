import CliquePowers.EntropyCondition

namespace CliquePowers.Entropy
open Finset Real
noncomputable section
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem Law.mass_le_one (P : Law α) (a : α) : P.mass a≤1 := by
  rw [←P.total]
  exact single_le_sum (fun x _ => P.nonneg x) (mem_univ _)

theorem term_nonneg {p : ℝ} (hp : 0≤p) (le : p≤1) : 0≤term p :=
  neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp (log_nonpos hp le))

theorem nats_nonneg (P : Law α) : 0≤nats P :=
  sum_nonneg (fun x _ => term_nonneg (P.nonneg x) (P.mass_le_one x))

/-- Conditional entropy at a single value in nats. Since division by zero in
the real field is zero, the sum is zero for an impossible conditioning value. -/
def givenAt (P : Law α) (X : α → γ) (T : α → β) (b : β) :=
  ∑ x : γ, term ((push P (fun a => (T a,X a))).mass (b,x) / (push P T).mass b)

theorem givenAt_null (P : Law α) (X : α → γ) (T : α → β) (b : β) (null : (push P T).mass b=0) :
    givenAt P X T b = 0 := by simp [givenAt,null]

private theorem row_mass (P : Law α) (T : α → β) (X : α → γ) (b : β) :
    ∑ x, (push P (fun a => (T a,X a))).mass (b,x)=(push P T).mass b := by
  rw [←fst_mass,push_comp]; rfl

theorem givenAt_nonneg (P : Law α) (X : α → γ) (T : α → β) (b : β) : 0≤givenAt P X T b := by
  apply sum_nonneg
  intro x _
  let J := push P (fun a => (T a,X a))
  let M := push P T
  have cap : J.mass (b,x) ≤ M.mass b := by
    rw [←row_mass P T X b]
    exact single_le_sum (fun y _ => J.nonneg (b,y)) (mem_univ x)
  apply term_nonneg (div_nonneg (J.nonneg _) (M.nonneg _))
  rcases (M.nonneg b).eq_or_lt with e|pos
  · change J.mass (b,x)/M.mass b ≤ 1; simp [←e]
  · exact (div_le_one pos).mpr cap

/-- The chain-rule difference equals the paper's average of entropies of
the conditional laws, including zero-probability observations. -/
theorem given_eq_average (P : Law α) (X : α → γ) (T : α → β) :
    given P X T = ∑ b, (push P T).mass b * givenAt P X T b := by
  let J := push P (fun a => (T a,X a))
  let M := push P T
  have row (b : β) : (∑ x, J.mass (b,x))=M.mass b := row_mass P T X b
  have point (b : β) (x : γ) : M.mass b * term (J.mass (b,x)/M.mass b) =
      term (J.mass (b,x)) + J.mass (b,x)*log (M.mass b) := by
    rcases (J.nonneg (b,x)).eq_or_lt with e|h
    · simp [←e]
    · have le : J.mass (b,x)≤M.mass b :=
        (single_le_sum (fun y _ => J.nonneg (b,y)) (mem_univ x)).trans_eq (row b)
      have pos := h.trans_le le
      simp only [term,log_div h.ne' pos.ne']
      field_simp
      ring
  change nats J - nats M = ∑ b, M.mass b * ∑ x, term (J.mass (b,x)/M.mass b)
  simp_rw [mul_sum,point,sum_add_distrib,←sum_mul,row]
  rw [nats,Fintype.sum_prod_type]
  simp [nats,term]

theorem given_nonneg (P : Law α) (X : α → γ) (T : α → β) : 0≤given P X T := by
  rw [given_eq_average]
  exact sum_nonneg (fun b _ => mul_nonneg ((push P T).nonneg _) (givenAt_nonneg P X T b))

end
end CliquePowers.Entropy
