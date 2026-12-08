import ColorfulKK.Variation
import Mathlib.Algebra.BigOperators.Field

namespace ColorfulKK
open Finset Real CliquePowers.Entropy EntropyTuran.Mixture
open scoped Classical
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]

def absContinuous (P Q : Law α) := ∀x,0<P.mass x → 0<Q.mass x
def klTerm (p q : ℝ) := p*(log p-log q)
def klNats (P Q : Law α) := ∑x,klTerm (P.mass x) (Q.mass x)
/-- Definition 6.6. The finite sum is used under support inclusion. -/
def klBits (P Q : Law α) := klNats P Q / log 2

theorem klTerm_mul {p u q v : ℝ} (p0 : 0≤p) (u0 : 0≤u) (q0 : 0<p → 0<q) (v0 : 0<u → 0<v) :
    klTerm (p*u) (q*v)=u*klTerm p q+p*klTerm u v := by
  rcases p0.eq_or_lt with h|hp
  · simp [←h,klTerm]
  rcases u0.eq_or_lt with h|hu
  · simp [←h,klTerm]
  simp only [klTerm,log_mul hp.ne' hu.ne',log_mul (q0 hp).ne' (v0 hu).ne']
  ring

theorem kl_chain (P Q : Law α) (K L : α→Law β) (ac : absContinuous P Q)
    (rows : ∀a,0<P.mass a → absContinuous (K a) (L a)) :
    klNats (joint P K) (joint Q L)=klNats P Q+∑a,P.mass a*klNats (K a) (L a) := by
  have row (a : α) (x : β) : klTerm (P.mass a*(K a).mass x) (Q.mass a*(L a).mass x)=
      (K a).mass x*klTerm (P.mass a) (Q.mass a)+P.mass a*klTerm ((K a).mass x) ((L a).mass x) := by
    rcases (P.nonneg a).eq_or_lt with h|h
    · simp [←h,klTerm]
    exact klTerm_mul (P.nonneg _) ((K _).nonneg _) (ac a) (rows a h x)
  simp only [klNats,joint,Fintype.sum_prod_type,row,sum_add_distrib,←sum_mul,Law.total,one_mul,←mul_sum]

theorem proposition6_9 (P : Law α) (K L : α→Law β) (rows : ∀a,0<P.mass a → absContinuous (K a) (L a)) :
    klBits (joint P K) (joint P L)=∑a,P.mass a*klBits (K a) (L a) := by
  simp only [klBits,kl_chain P P K L (fun _ pos=>pos) rows]
  have self : klNats P P=0 := by simp [klNats,klTerm]
  simp [self,←mul_div_assoc,←sum_div]

/-- Log-sum inequality on a finite subset, including zero-probability rows. -/
theorem restricted_kl (P Q : Law α) (ac : absContinuous P Q) (S : Finset α) :
    klTerm (eventMass P S) (eventMass Q S) ≤ ∑x∈S,klTerm (P.mass x) (Q.mass x) := by
  let p := eventMass P S
  let q := eventMass Q S
  have p0 : 0≤p := sum_nonneg fun x _=>P.nonneg x
  rcases p0.eq_or_lt with zero|pos
  · have xzero (x : α) (hx : x∈S) : P.mass x=0 :=
      (sum_eq_zero_iff_of_nonneg (fun y _=>P.nonneg y)).mp zero.symm x hx
    change klTerm p q≤_
    rw [←zero,sum_eq_zero (fun x hx=>by simp [xzero x hx,klTerm])]
    simp [klTerm]
  have qpos : 0<q := by
    obtain ⟨x,hx,h⟩ := (sum_pos_iff_of_nonneg (fun a _=>P.nonneg a)).mp pos
    exact (ac x h).trans_le (single_le_sum (fun a _=>Q.nonneg a) hx)
  have one (x : α) (hx : x∈S) :
      P.mass x*(log p-log q) - klTerm (P.mass x) (Q.mass x) ≤ Q.mass x*p/q-P.mass x := by
    rcases (P.nonneg x).eq_or_lt with zero|pp
    · simp [←zero,klTerm,div_nonneg (mul_nonneg (Q.nonneg _) pos.le) qpos.le]
    have qq := ac x pp
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (mul_pos qq pos) (mul_pos qpos pp))) pp.le
    rw [log_div (mul_pos qq pos).ne' (mul_pos qpos pp).ne',log_mul qq.ne' pos.ne',log_mul qpos.ne' pp.ne'] at h
    have eq : P.mass x*(Q.mass x*p/(q*P.mass x)-1)=Q.mass x*p/q-P.mass x := by field_simp
    rw [eq] at h
    unfold klTerm; linarith
  have bound := sum_le_sum one
  rw [sum_sub_distrib,←sum_mul,sum_sub_distrib,←sum_div,←sum_mul] at bound
  change p*(log p-log q)-_≤q*p/q-p at bound
  rw [show q*p/q=p by field_simp] at bound
  change p*(log p-log q)≤_
  linarith

end
end ColorfulKK
