import EvenDegeneracy.Random.BlockUniform

namespace EvenDegeneracy.Random.BlockParity
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {A J : Type*} {B : J→Type*} [Fintype A] [Fintype J] [∀j,Fintype (B j)]
variable [DecidableEq A] [DecidableEq J] [∀j,DecidableEq (B j)] [Nonempty A] [Nonempty J]

/-- The number of compatible choices of the blockwise row strings in the proof of Lemma 3.16. -/
theorem compatible_profiles (w : Joined A B) (even : (∑i,w i)=0) :
    (univ.filter (fun v : Word A B=>collapse v=w ∧ ∀j,(∑i,v j i)=0)).card =
      2^((Fintype.card A-1)*(Fintype.card J-1)) := by
  let n := Fintype.card A
  let k := Fintype.card J
  let b := ∑j,Fintype.card (B j)
  let N := (univ.filter (fun v : Word A B=>collapse v=w ∧ ∀j,(∑i,v j i)=0)).card
  let Q (j : J) := fixedLaw (I:=A⊕B j) 0
  let g (j : J) := 2/(2:ℝ)^(n+Fintype.card (B j))
  have prod : (∏j,g j) = (2:ℝ)^k/2^(k*n+b) := by
    simp only [g,prod_div_distrib,prod_const,card_univ,prod_pow_eq_pow_sum,sum_add_distrib,sum_const,nsmul_eq_mul,k,b]
    rfl
  have mass (v : Word A B) : (independentBlocks Q).mass v =
      if ∀j,(∑i,v j i)=0 then ∏j,g j else 0 := by
    have val (j) := fixedLaw_exact (I:=A⊕B j) 0 (v j)
    simp only [independentBlocks,Q,val,Fintype.card_sum,Fintype.prod_ite_zero,g,n]
  have h := collapse_exact Q (fun j=>fixedLaw_exact 0) w
  rw [push_mass,if_pos even] at h
  have form : ((N:ℝ)*(2^k/2^(k*n+b)))=2/2^(n+b) := by
    rw [←prod]
    have count : (∑v : Word A B, if collapse v=w then (independentBlocks Q).mass v else 0) = (N:ℝ)*∏j,g j := by
      simp only [mass,←ite_and,←sum_filter,sum_const,nsmul_eq_mul,N]
    rwa [count,Fintype.card_sum,Fintype.card_sigma] at h
  have hn : 0<n := Fintype.card_pos
  have hk : 0<k := Fintype.card_pos
  have id : (n-1)*(k-1)+k+(n+b)=k*n+b+1 := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hu,hv]; simp; ring
  have eq : ((2:ℝ)^((n-1)*(k-1))*(2^k/2^(k*n+b)))=2/2^(n+b) := by
    field_simp
    simpa only [pow_add,pow_one,mul_assoc,mul_comm,mul_left_comm] using congrArg (fun q : ℕ=>(2:ℝ)^q) id
  have result : (N:ℝ)=(2:ℝ)^((n-1)*(k-1)) := mul_right_cancel₀ (by positivity) (form.trans eq.symm)
  exact_mod_cast result

end
end EvenDegeneracy.Random.BlockParity
