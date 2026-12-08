import EntropyTuran.Mixture

namespace EntropyTuran.Tents
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem joint_fst (P : Law α) (L : α → Law γ) : push (joint P L) Prod.fst = P := by
  apply Law.ext_mass
  intro a
  simp [push_mass, joint, Fintype.sum_prod_type, ← mul_sum, Law.total]

private theorem joint_map (P : Law α) (t : α → β) (L : β → Law γ) :
    push (joint P (fun a => L (t a))) (fun q => (t q.1,q.2)) = joint (push P t) L := by
  apply Law.ext_mass
  rintro ⟨b,c⟩
  simp only [push_mass, Fintype.sum_prod_type, Prod.mk.injEq, joint, sum_mul]
  apply sum_congr rfl
  intro a _
  by_cases h : t a = b <;> simp [h]

/-- Row normalization gives the conditional law. At impossible observations
we can use the unconditional second marginal. -/
private def row (Q : Law (β × γ)) (b : β) : Law γ :=
  if pos : 0 < (push Q Prod.fst).mass b then
    ⟨fun c => Q.mass (b,c) / (push Q Prod.fst).mass b,fun c => div_nonneg (Q.nonneg _) pos.le,by
      simp only [div_eq_mul_inv, ←sum_mul, ←fst_mass]
      exact mul_inv_cancel₀ pos.ne'⟩
  else push Q Prod.snd

private theorem joint_row (Q : Law (β × γ)) : joint (push Q Prod.fst) (row Q) = Q := by
  apply Law.ext_mass
  rintro ⟨b,c⟩
  let M := push Q Prod.fst
  rcases (M.nonneg b).eq_or_lt with h | h
  · have zero : Q.mass (b,c) = 0 := by
      apply le_antisymm _ (Q.nonneg _)
      rw [h]
      exact (single_le_sum (s:=univ) (fun j _ => Q.nonneg (b,j)) (mem_univ c)).trans_eq
        (fst_mass Q b).symm
    change M.mass b * _ = _
    rw [←h,zero_mul,zero]
  · change M.mass b * (row Q b).mass c = _
    rw [row, dif_pos h]
    change M.mass b * (Q.mass (b,c) / M.mass b) = Q.mass (b,c)
    field_simp

/-- One vertex of the induction in Lemma 6.5. Given a map on the old
vertices, append a value on the new vertex conditionally independently of
all old vertices outside its specified partial edge. -/
theorem glue (P : Law α) (t : α → β) (Q : Law (β × γ))
    (agreement : push P t = push Q Prod.fst) :
    ∃ R : Law (α × γ), push R Prod.fst = P ∧
      push R (fun z => (t z.1,z.2)) = Q ∧
      nats R = nats P + nats Q - nats (push P t) := by
  let L := row Q
  refine ⟨joint P (fun a => L (t a)), joint_fst .., ?_, ?_⟩
  · rw [joint_map, agreement]
    exact joint_row Q
  · have old := joint_entropy (push Q Prod.fst) L
    rw [show joint (push Q Prod.fst) L = Q from joint_row Q, ←agreement] at old
    rw [joint_entropy, ←push_expect P t (fun b => nats (L b))]
    linarith

end
end EntropyTuran.Tents
