import KKEntropy.Disjoint

namespace KKEntropy
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {Y X : Type*} [Fintype Y] [Fintype X]

/-- Exchanging the last two coordinates preserves the law of the prefix
and either of these coordinates. -/
theorem symmetric_last_marginal {T : Type*} [Fintype T] (P : Law ((T×X)×X))
    (sym : ∀ t x y, P.mass ((t,x),y)=P.mass ((t,y),x)) :
    push P (fun z => (z.1.1,z.2))=push P Prod.fst := by
  classical
  let e : ((T×X)×X) ≃ ((T×X)×X) :=
    ⟨fun z => ((z.1.1,z.2),z.1.2),fun z => ((z.1.1,z.2),z.1.2),fun _ => rfl,fun _ => rfl⟩
  apply Law.ext_mass
  intro z
  rw [push_mass,push_mass]
  let f := fun w : (T×X)×X => if w.1=z then P.mass w else 0
  calc
    _ = ∑ w, f (e w) := by
      apply sum_congr rfl
      rintro ⟨⟨t,x⟩,y⟩ _
      simp only [f,e,Equiv.coe_fn_mk,sym t x y]
    _ = _ := e.sum_comp f

/-- An empty forbidden neighborhood gives ordinary conditional subadditivity. -/
theorem zero_decrement {T : Type*} [Fintype T] (P : Law ((T×X)×X))
    (symm : push P (fun z => (z.1.1,z.2))=push P Prod.fst) :
    exp (nats P-nats (push P Prod.fst)) ≤ exp (nats (push P Prod.fst)-nats (push P (fun z => z.1.1))) := by
  have h := conditional_pair P (fun z => z.1.1) (fun z => z.1.2) Prod.snd symm.symm
  rw [nats_push_inj P _ (fun _ _ eq => eq)] at h
  apply exp_le_exp.mpr
  linarith

private theorem row_sum (N : Y→Finset X) (P : Law Y) {c : ℕ} (hc : 0<c)
    (regular : ∀ y, 0<P.mass y → (N y).card=c) (y : Y) :
    (∑ x, if x∈N y then P.mass y/(c:ℝ) else 0)=P.mass y := by
  rcases (P.nonneg y).eq_or_lt with zero|pos
  · simp [←zero]
  · simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,regular y pos]
    field_simp [Nat.cast_ne_zero.mpr hc.ne']

/-- Draw y with law P and then choose uniformly among the c bad extensions.
At points of zero probability the fiber size does not affect this law. -/
def badLaw (P : Law Y) (N : Y→Finset X) {c : ℕ} (hc : 0<c)
    (regular : ∀ y, 0<P.mass y → (N y).card=c) : Law (Y×X) where
  mass z := if z.2∈N z.1 then P.mass z.1/c else 0
  nonneg z := by split <;> first | exact div_nonneg (P.nonneg _) (Nat.cast_nonneg _) | exact le_rfl
  total := by rw [Fintype.sum_prod_type]; simpa only [row_sum N P hc regular] using P.total

theorem badLaw_fst (P : Law Y) (N : Y→Finset X) {c : ℕ} (hc : 0<c)
    (regular : ∀ y, 0<P.mass y → (N y).card=c) :
    push (badLaw P N hc regular) Prod.fst=P := by
  apply Law.ext_mass
  intro y
  rw [fst_mass]
  exact row_sum N P hc regular y

theorem badLaw_nats (P : Law Y) (N : Y→Finset X) {c : ℕ} (hc : 0<c)
    (regular : ∀ y, 0<P.mass y → (N y).card=c) :
    nats (badLaw P N hc regular) = nats P+log c := by
  have cpos : 0<(c:ℝ) := Nat.cast_pos.mpr hc
  have row (y : Y) : (∑ x, term (if x∈N y then P.mass y/(c:ℝ) else 0)) =
      term (P.mass y)+P.mass y*log c := by
    rcases (P.nonneg y).eq_or_lt with zero|pos
    · simp [←zero]
    · simp_rw [apply_ite term,term_zero]
      rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,regular y pos]
      rw [term,term,log_div pos.ne' cpos.ne']
      field_simp
      ring
  change (∑ z : Y×X, term (if z.2∈N z.1 then P.mass z.1/c else 0))=_
  rw [Fintype.sum_prod_type]
  simp only [row,sum_add_distrib,←sum_mul,P.total,one_mul,nats]

/-- Conditional form used for the adjacent factors in the proof of Theorem
4.4. The good law need only have the stated symmetries in its two marginals. -/
theorem regular_decrement {T : Type*} [Fintype T] (P : Law ((T×X)×X))
    (N : T×X→Finset X) {c : ℕ} (hc : 0<c)
    (regular : ∀ z, 0<(push P Prod.fst).mass z → (N z).card=c)
    (good : ∀ z, z.2∈N z.1 → P.mass z=0)
    (symm : push P (fun z => (z.1.1,z.2))=push P Prod.fst)
    (balanced : push (badLaw (push P Prod.fst) N hc regular) (fun z => (z.1.1,z.2))=push P Prod.fst) :
    exp (nats P-nats (push P Prod.fst)) + c ≤ exp (nats (push P Prod.fst)-nats (push P (fun z => z.1.1))) := by
  let Q := badLaw (push P Prod.fst) N hc regular
  have sep (z : (T×X)×X) : P.mass z=0 ∨ Q.mass z=0 := by
    by_cases h : z.2∈N z.1
    · exact Or.inl (good z h)
    · exact Or.inr (by simp [Q,badLaw,h])
  have bound := conditional_disjoint P Q (badLaw_fst ..).symm symm balanced sep
  rw [show nats Q=_ from badLaw_nats ..,add_sub_cancel_left,exp_log (Nat.cast_pos.mpr hc)] at bound
  exact bound

end
end KKEntropy
