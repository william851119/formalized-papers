import ColorfulKK.JointVariation

namespace ColorfulKK
open Finset CliquePowers.Entropy EntropyTuran.Mixture
noncomputable section

private def bernoulli (p : ℝ) (hp : 0≤p) (hle : p≤1) : Law Bool where
  mass b := if b then 1-p else p
  nonneg b := by cases b <;> simp [hp,hle]
  total := by simp

private def center : Law Bool := bernoulli (3/5) (by norm_num) (by norm_num)
private def center' : Law Bool := bernoulli (2/5) (by norm_num) (by norm_num)
private def conditional : Bool→Law Bool
  | false => bernoulli (2/3) (by norm_num) (by norm_num)
  | true => bernoulli 1 (by norm_num) (by norm_num)
private def conditional' (b : Bool) := conditional (!b)

/-- The two adjacent pairs have distance 1/5 and the conditionally independent
triples have distance 7/15. All variables in this example are binary. -/
theorem proposition6_16_counterexample :
    ∃ (P Q : Law Bool) (A A' C C' : Bool→Law Bool),
      tv (joint P A) (joint Q A')=1/5 ∧ tv (joint P C) (joint Q C')=1/5 ∧
      tv (fork P A C) (fork Q A' C')=7/15 := by
  refine ⟨center,center',conditional,conditional',conditional,conditional',?_⟩
  norm_num [tv,fork,joint,Fintype.sum_prod_type,Fintype.sum_bool,center,center',conditional,conditional',bernoulli,abs_of_nonneg]

theorem proposition6_16_printed_false :
    ¬∀(P Q : Law Bool) (A A' C C' : Bool→Law Bool) (x y : ℝ),0<x → 0<y →
      tv (joint P A) (joint Q A')≤x → tv (joint P C) (joint Q C')≤y →
      tv (fork P A C) (fork Q A' C')≤x+y := by
  obtain ⟨P,Q,A,A',C,C',ab,bc,abc⟩ := proposition6_16_counterexample
  intro claim
  have fail := claim P Q A A' C C' (1/5) (1/5) (by norm_num) (by norm_num) ab.le bc.le
  rw [abc] at fail
  norm_num at fail

end
end ColorfulKK
