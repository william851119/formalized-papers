import EvenDegeneracy.Random.FairParity

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {J U V : Type*} [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
variable {X Y : J→Type*} [∀j,Fintype (X j)] [∀j,Fintype (Y j)]

def independentBlocks (P : ∀j,Law (X j)) : Law (∀j,X j) where
  mass x := ∏j,(P j).mass (x j)
  nonneg x := prod_nonneg (fun j _=>(P j).nonneg _)
  total := by rw [←Fintype.prod_sum]; simp [Law.total]

theorem push_blocks (P : ∀j,Law (X j)) (f : ∀j,X j→Y j) :
    push (independentBlocks P) (fun x j=>f j (x j))=independentBlocks (fun j=>push (P j) (f j)) := by
  apply Law.ext_mass
  intro y
  simp only [push_mass,independentBlocks,Fintype.prod_sum,Fintype.prod_ite_zero,funext_iff]

theorem close_mass_bounds (P Q : Law U) {ε : ℝ} (small : ε<1) (h : Close ε P Q) (x : U) :
    (1-ε)*Q.mass x≤P.mass x ∧ (1-ε)*P.mass x≤Q.mass x := by
  have both := event_bounds P Q h (fun a=>a=x)
  simp only [prob,sum_ite_eq',mem_univ,if_true] at both
  refine ⟨both.1,?_⟩
  have ep := sub_pos.mpr small
  have b : P.mass x≤Q.mass x/(1-ε) := by simpa only [div_eq_inv_mul] using both.2
  simpa only [mul_comm] using (le_div_iff₀ ep).mp b

theorem push_close (P Q : Law U) (f : U→V) {ε : ℝ} (small : ε<1) (h : Close ε P Q) :
    Close ε (push P f) (push Q f) := by
  apply close_of_mul_bounds small
  · intro v
    simpa only [prob_push] using (event_bounds P Q h (fun u=>f u=v)).1
  · intro v
    have b := (event_bounds P Q h (fun u=>f u=v)).2
    rw [←prob_push,←prob_push,←div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr small)] at b
    simpa only [mul_comm] using b

theorem close_blocks (P Q : ∀j,Law (X j)) {ε δ : ℝ} (small : ε<1) (ds : δ<1)
    (budget : (Fintype.card J:ℝ)*ε≤δ) (all : ∀j,Close ε (P j) (Q j)) :
    Close δ (independentBlocks P) (independentBlocks Q) := by
  have fac : 1-δ≤(1-ε)^Fintype.card J := by
    have bern := one_add_mul_le_pow (a:= -ε) (by linarith) (Fintype.card J)
    simp only [mul_neg,←sub_eq_add_neg] at bern
    linarith
  have coeff := sub_nonneg.mpr small.le
  apply close_of_mul_bounds ds
  · intro x
    have h := prod_le_prod (s:=univ) (fun j _=>mul_nonneg coeff ((Q j).nonneg (x j)))
      (fun j _=>(close_mass_bounds (P j) (Q j) small (all j) (x j)).1)
    simp only [prod_mul_distrib,prod_const,card_univ] at h
    exact (mul_le_mul_of_nonneg_right fac ((independentBlocks Q).nonneg x)).trans h
  · intro x
    have h := prod_le_prod (s:=univ) (fun j _=>mul_nonneg coeff ((P j).nonneg (x j)))
      (fun j _=>(close_mass_bounds (P j) (Q j) small (all j) (x j)).2)
    simp only [prod_mul_distrib,prod_const,card_univ] at h
    exact (mul_le_mul_of_nonneg_right fac ((independentBlocks P).nonneg x)).trans h

theorem iid_relabel (e : U≃V) [DecidableEq U] [DecidableEq V] {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    push (iidBits p hp hq U) (fun x v=>x (e.symm v))=iidBits p hp hq V := by
  let f := e.arrowCongr (Equiv.refl Bit)
  change push (iidBits p hp hq U) f=_
  apply Law.ext_mass
  intro y
  rw [push_mass]
  simp only [Equiv.apply_eq_iff_eq_symm_apply,sum_ite_eq',mem_univ,if_true,iidBits]
  exact Equiv.prod_comp e (fun v=>bitMass p (y v))

theorem fixed_relabel (e : U≃V) [DecidableEq U] [DecidableEq V] {ε : ℝ} (small : ε<1)
    (P : Law (U→Bit)) (b : Bit) (h : FixParityUniform ε P b) :
    FixParityUniform ε (push P (fun x v=>x (e.symm v))) b := by
  let f := e.arrowCongr (Equiv.refl Bit)
  obtain ⟨Q,hQ,close⟩ := h
  refine ⟨push Q f,?_,push_close P Q f small close⟩
  intro y
  rw [push_mass]
  simp only [Equiv.apply_eq_iff_eq_symm_apply,sum_ite_eq',mem_univ,if_true]
  have sums : (∑u,f.symm y u)=∑v,y v := Equiv.sum_comp e y
  rw [hQ (f.symm y),sums,Fintype.card_congr e]

end
end EvenDegeneracy.Random
