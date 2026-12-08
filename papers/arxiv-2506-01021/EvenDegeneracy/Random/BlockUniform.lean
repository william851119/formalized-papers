import EvenDegeneracy.Random.BlockParity

namespace EvenDegeneracy.Random.BlockParity
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {A J : Type*} {B : J→Type*} [Fintype A] [Fintype J] [∀j,Fintype (B j)]
variable [DecidableEq A] [DecidableEq J] [∀j,DecidableEq (B j)] [Nonempty A] [Nonempty J]

theorem collapse_exact (Q : ∀j,Law (A ⊕ B j→Bit)) (fixed : ∀j,FixedParity (Q j) 0) :
    FixedParity (push (independentBlocks Q) collapse) 0 := by
  apply exact_of_invariance
  · intro w off
    rw [push_mass]
    apply sum_eq_zero
    intro x _
    by_cases eq : collapse x=w
    · rw [if_pos eq]
      have bad : ∃j,(∑i,x j i)≠0 := by
        by_contra! all
        exact off (by rw [←eq,collapse_total]; simp only [all,sum_const_zero])
      obtain ⟨j,hj⟩ := bad
      exact prod_eq_zero (mem_univ j) (by rw [fixed j (x j),if_neg hj])
    · simp [eq]
  · intro x y hx hy
    have even : (∑i,(y-x) i)=0 := by simp only [Pi.sub_apply,sum_sub_distrib,hx,hy,sub_self]
    obtain ⟨v,hv,good⟩ := lift_even (y-x) even
    have preserve (z : Word A B) : (independentBlocks Q).mass (z+v)=(independentBlocks Q).mass z := by
      apply prod_congr rfl
      intro j _
      rw [fixed j ((z+v) j),fixed j (z j)]
      simp only [Pi.add_apply,sum_add_distrib,good,add_zero]
    simp only [push_mass]
    conv_rhs => rw [←Equiv.sum_comp (Equiv.addRight v)]
    apply sum_congr rfl
    intro z _
    have obs : collapse (z+v)=y ↔ collapse z=x := by
      rw [collapse_add,hv,←eq_sub_iff_add_eq]
      have eq : y-(y-x)=x := by abel
      rw [eq]
    change (if collapse z=x then (independentBlocks Q).mass z else 0)=
      (if collapse (z+v)=y then (independentBlocks Q).mass (z+v) else 0)
    simp only [obs,preserve]

theorem collapse_close (P : ∀j,Law (A ⊕ B j→Bit)) {ε δ : ℝ}
    (es : ε<1) (ds : δ<1) (budget : (Fintype.card J:ℝ)*ε≤δ)
    (each : ∀j,FixParityUniform ε (P j) 0) :
    FixParityUniform δ (push (independentBlocks P) collapse) 0 := by
  choose Q fixed close using each
  exact ⟨_,collapse_exact Q fixed,push_close _ _ _ ds (close_blocks P Q es ds budget close)⟩

end
end EvenDegeneracy.Random.BlockParity
