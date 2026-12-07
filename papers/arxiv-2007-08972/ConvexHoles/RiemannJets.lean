import ConvexHoles.RiemannSequence
import ConvexHoles.TowerOrders
import Mathlib.Algebra.BigOperators.Finsupp.Basic

namespace ConvexHoles
open Finset Module Submodule WithZero
open scoped WithZero
noncomputable section

variable {P K : Type*} [Field K] [Algebra BitField K]

/-- The divisor space L(D), defined by the actual valuation bound at every place. -/
def divisorSpace (v : P → Valuation K ℤᵐ⁰) (D : P →₀ ℤ) : Submodule BitField K where
  carrier := {x | ∀ p,v p x≤exp (D p)}
  zero_mem' := by simp
  add_mem' := fun ha hb p => ((v p).map_add ..).trans (max_le (ha p) (hb p))
  smul_mem' := by
    intro c x hx p
    have cases : c=0 ∨ c=1 := by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases cases with rfl|rfl
    · simp
    · simpa using hx p

def divisorDegree (degree : P → ℕ) : (P →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun p => (degree p:ℤ) • AddMonoidHom.id ℤ

@[simp] private theorem divisorDegree_single (degree : P → ℕ) (p : P) (c : ℤ) :
    divisorDegree degree (Finsupp.single p c)=(degree p:ℤ)*c := by
  simp [divisorDegree,Finsupp.liftAddHom_apply]

def jetDivisor {s : ℕ} (Q : P) (S : Fin s → P) (N : ℕ) (a : Fin s → ℕ) : P →₀ ℤ :=
  Finsupp.single Q (N:ℤ) - ∑ i,Finsupp.single (S i) (a i:ℤ)

private theorem jetDivisor_at {s : ℕ} (Q : P) (S : Fin s → P) (inj : Function.Injective S)
    (different : ∀ i,S i≠Q) (N : ℕ) (a : Fin s → ℕ) (i : Fin s) :
    jetDivisor Q S N a (S i)= -(a i:ℤ) := by
  classical
  simp only [jetDivisor,Finsupp.sub_apply,Finsupp.single_eq_of_ne (different i),Finsupp.finset_sum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ ne
    exact Finsupp.single_eq_of_ne (inj.ne ne.symm)
  · simp

private theorem jetDivisor_away {s : ℕ} (Q : P) (S : Fin s → P) (N : ℕ) (a : Fin s → ℕ)
    (p : P) (away : ∀ i,S i≠p) :
    jetDivisor Q S N a p=Finsupp.single Q (N:ℤ) p := by
  classical
  simp [jetDivisor,Finsupp.finset_sum_apply,Finsupp.single_eq_of_ne,away]

private theorem jetDivisor_degree {s : ℕ} (degree : P → ℕ) (Q : P) (rational : degree Q=1)
    (S : Fin s → P) (N : ℕ) (a : Fin s → ℕ) :
    divisorDegree degree (jetDivisor Q S N a)=(N:ℤ) - (∑ i,a i*degree (S i):ℕ) := by
  simp [jetDivisor,rational,Nat.cast_sum,Nat.cast_mul,mul_comm]

/-- Computing the kernel of simultaneous truncation on L(NQ) yields
exactly L(NQ−∑ aᵢPᵢ), as a linear equivalence. -/
def divisorJetKernel {s : ℕ} {κ : Fin s → Type*} [∀ i,Field (κ i)] [∀ i,Algebra BitField (κ i)]
    (v : P → Valuation K ℤᵐ⁰) (Q : P) (S : Fin s → P) (inj : Function.Injective S)
    (different : ∀ i,S i≠Q) (c : (i : Fin s) → ℕ → K →ₗ[BitField] κ i)
    (vanishes : ∀ i a x,v (S i) x≤1 →
      ((∀ r : Fin a,c i r x=0) ↔ v (S i) x≤exp (-(a:ℤ))))
    (N : ℕ) (a : Fin s → ℕ) :
    ((localJetMap c a).domRestrict (divisorSpace v (Finsupp.single Q (N:ℤ)))).ker ≃ₗ[BitField]
      divisorSpace v (jetDivisor Q S N a) := by
  classical
  let W := divisorSpace v (Finsupp.single Q (N:ℤ))
  let ker := ((localJetMap c a).domRestrict W).ker
  let E := ker.equivMapOfInjective W.subtype W.injective_subtype
  refine E.trans (LinearEquiv.ofEq _ _ ?_)
  ext x
  constructor
  · rintro ⟨⟨y,hy⟩,inK,rfl⟩
    change localJetMap c a y=0 at inK
    intro p
    by_cases hit : ∃ i,S i=p
    · obtain ⟨i,rfl⟩ := hit
      rw [jetDivisor_at Q S inj different N a i]
      have reg : v (S i) y≤1 := by simpa [Finsupp.single_eq_of_ne (different i)] using hy (S i)
      apply (vanishes i (a i) y reg).mp
      intro r
      exact congrFun (congrFun inK i) r
    · push_neg at hit
      rw [jetDivisor_away Q S N a p hit]
      exact hy p
  · intro hx
    have atS (i : Fin s) : v (S i) x≤exp (-(a i:ℤ)) := by
      simpa only [jetDivisor_at Q S inj different N a i] using hx (S i)
    have reg (i : Fin s) : v (S i) x≤1 :=
      (atS i).trans (by rw [←exp_zero (M:=ℤ),exp_le_exp]; omega)
    have inW : x∈W := by
      intro p
      by_cases hit : ∃ i,S i=p
      · obtain ⟨i,rfl⟩ := hit
        simpa only [Finsupp.single_eq_of_ne (different i),exp_zero] using reg i
      · push_neg at hit
        simpa only [jetDivisor_away Q S N a p hit] using hx p
    refine ⟨⟨x,inW⟩,?_,rfl⟩
    change localJetMap c a x=0
    funext i r
    exact (vanishes i (a i) x (reg i)).mpr (atS i) r

/-- The geometric sequence implication in the all-dimensional construction.
The only dimension inputs are the ordinary large-degree Riemann–Roch
formula and vanishing of divisor spaces of negative degree. -/
theorem binary_sequence_of_places {s : ℕ} (hs : 2≤s) {κ : Fin s → Type*}
    [∀ i,Field (κ i)] [∀ i,Algebra BitField (κ i)]
    (v : P → Valuation K ℤᵐ⁰) (degree : P → ℕ) (g : ℕ)
    [∀ D,FiniteDimensional BitField (divisorSpace v D)]
    (rr : ∀ (D : P →₀ ℤ),2*(g:ℤ)-1≤divisorDegree degree D →
      (finrank BitField (divisorSpace v D):ℤ)=divisorDegree degree D+1-g)
    (negative : ∀ (D : P →₀ ℤ),divisorDegree degree D<0 → divisorSpace v D=⊥)
    (Q : P) (rational : degree Q=1) (S : Fin s → P) (inj : Function.Injective S)
    (different : ∀ i,S i≠Q) (positive : ∀ i,0<degree (S i))
    (b : ∀ i,κ i ≃ₗ[BitField] (Fin (degree (S i)) → BitField))
    (c : (i : Fin s) → ℕ → K →ₗ[BitField] κ i)
    (vanishes : ∀ i a x,v (S i) x≤1 →
      ((∀ r : Fin a,c i r x=0) ↔ v (S i) x≤exp (-(a:ℤ)))) :
    ∃ X : BinaryExpansion s,ExactSequence X (g+∑ i,(degree (S i)-1)) := by
  classical
  let W (N : ℕ) := divisorSpace v (Finsupp.single Q (N:ℤ))
  have mono : Monotone W := by
    intro a b ab x hx p
    apply (hx p).trans
    apply exp_le_exp.mpr
    by_cases h : p=Q
    · subst p; simpa using ab
    · simp only [Finsupp.single_eq_of_ne h,le_refl]
  apply sequence_from_riemann_spaces (fun i => degree (S i)) positive b c W mono g hs
  · intro N a room
    have E := divisorJetKernel v Q S inj different c vanishes N a
    rw [E.finrank_eq]
    have dg := jetDivisor_degree degree Q rational S N a
    have eqn := rr (jetDivisor Q S N a) (by rw [dg]; omega)
    rw [dg] at eqn
    omega
  · intro N a small
    have E := divisorJetKernel v Q S inj different c vanishes N a
    have zero := negative (jetDivisor Q S N a) (by rw [jetDivisor_degree degree Q rational]; omega)
    apply Submodule.finrank_eq_zero.mp
    rw [E.finrank_eq,zero,finrank_bot]

end
end ConvexHoles
