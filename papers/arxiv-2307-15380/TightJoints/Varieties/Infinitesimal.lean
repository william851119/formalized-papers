import TightJoints.Varieties.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

namespace TightJoints.Varieties
open Module MvPolynomial Curves Finset
noncomputable section
variable {K : Type*} [Field K] {d k : ℕ}

def originIdeal (k : ℕ) (K : Type*) [Field K] : Ideal (Ambient k K) := RingHom.ker (eval (0 : Point k K))
abbrev JetRing (k : ℕ) (K : Type*) [Field K] (r : ℕ) := Ambient k K ⧸ (originIdeal k K)^r
abbrev jetQuot (k : ℕ) (K : Type*) [Field K] (r : ℕ) := Ideal.Quotient.mkₐ K ((originIdeal k K)^r)

def linearPart (v : Fin k→K) : Ambient k K := ∑ i, MvPolynomial.C (v i)*MvPolynomial.X i

theorem linearPart_mem (w : Fin k→K) : linearPart w ∈ originIdeal k K := by
  change eval (0 : Point k K) _=0; simp [linearPart]

theorem linearPart_add (v w : Fin k→K) : linearPart (v+w)=linearPart v+linearPart w := by
  simp [linearPart,Pi.add_apply,add_mul,sum_add_distrib]

theorem linearPart_smul (a : K) (v : Fin k→K) : linearPart (a • v)=MvPolynomial.C a*linearPart v := by
  simp [linearPart,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

def differential (p u : Point d K) (f : Ambient d K) : K := ∑ j, u j*eval p (pderiv j f)

theorem differential_mul (p u : Point d K) (f g : Ambient d K) :
    differential p u (f*g)=eval p f * differential p u g + eval p g * differential p u f := by
  unfold differential
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro j _ <;> ring

theorem differential_X (p u : Point d K) (j : Fin d) : differential p u (MvPolynomial.X j)=u j := by
  simp [differential,pderiv_X,Pi.single_apply,mul_ite]

/-- Evaluation at the dual-number point with these k first-order tangent
directions. A regular function is sent to its value plus its differential. -/
def firstOrder (p : Point d K) (v : Fin k→Point d K) : Ambient d K →ₐ[K] JetRing k K 2 := by
  let lin (f : Ambient d K) := linearPart (fun i => differential p (v i) f)
  let F (f : Ambient d K) := MvPolynomial.C (eval p f)+lin f
  let π := jetQuot k K 2
  have lzero (a : K) : lin (MvPolynomial.C a)=0 := by simp [lin,linearPart,differential]
  have ladd (f g : Ambient d K) : lin (f+g)=lin f+lin g := by
    unfold lin; rw [←linearPart_add]; congr 1; funext i; simp [differential,mul_add,sum_add_distrib]
  have lmul (f g : Ambient d K) : lin (f*g)=MvPolynomial.C (eval p f)*lin g+MvPolynomial.C (eval p g)*lin f := by
    unfold lin; rw [←linearPart_smul,←linearPart_smul,←linearPart_add]
    congr 1; funext i; simp [Pi.smul_apply,differential_mul]
  refine {
    toFun := fun f => π (F f)
    map_zero' := by simp [F,lin,linearPart,differential]
    map_one' := by simp [F,lin,linearPart,differential]
    map_add' := fun f g => by simp only [F,map_add,ladd]; abel
    map_mul' := fun f g => ?_
    commutes' := fun a => by simp [F,lzero] }
  change π (F (f*g))=π (F f)*π (F g)
  rw [←map_mul]; apply Ideal.Quotient.eq.mpr
  have eq : F (f*g)-F f*F g= -(lin f*lin g) := by
    simp only [F,lmul,map_mul]; ring
  rw [eq,Submodule.pow_succ,Submodule.pow_one]
  exact (originIdeal k K*originIdeal k K).neg_mem (Ideal.mul_mem_mul (linearPart_mem _) (linearPart_mem _))

theorem firstOrder_X (p : Point d K) (v : Fin k→Point d K) (j : Fin d) :
    firstOrder p v (MvPolynomial.X j)=jetQuot k K 2 (MvPolynomial.C (p j)+linearPart (fun i => v i j)) := by
  change jetQuot k K 2 (MvPolynomial.C (eval p (MvPolynomial.X j))+_) = _
  simp only [eval_X,differential_X]

namespace Variety
variable (V : Variety K d)

def firstAt (p : Point d K) (hp : V.On p) (v : Fin k→Point d K) (tv : ∀ i, v i∈V.tangent p) :
    V.Ring →ₐ[K] JetRing k K 2 :=
  Ideal.Quotient.liftₐ V.ideal (firstOrder p v) fun f hf => by
    change jetQuot k K 2 (MvPolynomial.C (eval p f) + linearPart (fun i => differential p (v i) f))=0
    have zero (i) : differential p (v i) f=0 := tv i f hf
    simp [hp f hf,zero,linearPart]

@[simp] theorem firstAt_X (p : Point d K) (hp : V.On p) (v : Fin k→Point d K) (tv : ∀ i, v i∈V.tangent p)
    (j : Fin d) : V.firstAt p hp v tv (V.restrict (MvPolynomial.X j)) =
      jetQuot k K 2 (MvPolynomial.C (p j)+linearPart (fun i => v i j)) := firstOrder_X ..

end Variety
end
end TightJoints.Varieties
