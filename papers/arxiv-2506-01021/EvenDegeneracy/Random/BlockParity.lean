import EvenDegeneracy.Random.IndependentBlocks

namespace EvenDegeneracy.Random.BlockParity
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {A J : Type*} {B : J→Type*} [Fintype A] [Fintype J] [∀j,Fintype (B j)]

abbrev Word (A : Type*) (B : J→Type*) := ∀j,A ⊕ B j→Bit
abbrev Joined (A : Type*) (B : J→Type*) := A ⊕ (Σj,B j) → Bit

def collapse (v : Word A B) : Joined A B :=
  Sum.elim (fun a=>∑j,v j (.inl a)) (fun c=>v c.1 (.inr c.2))

omit [Fintype A] [∀j,Fintype (B j)] in
theorem collapse_add (v w : Word A B) : collapse (v+w)=collapse v+collapse w := by
  funext c
  cases c with
  | inl a => simp [collapse,sum_add_distrib]
  | inr c => rfl

theorem collapse_total (v : Word A B) : (∑i,collapse v i)=∑j,∑i,v j i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [collapse,Sum.elim_inl,Sum.elim_inr,Fintype.sum_sum_type,sum_add_distrib]
  rw [sum_comm (s:=(univ : Finset A))]

theorem bit_eq_of_add_zero (a b : Bit) (h : a+b=0) : a=b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;> first | rfl | contradiction

theorem bit_add_self (a : Bit) : a+a=0 := by rcases bit_cases a with rfl|rfl <;> rfl

/-- Every compatible profile in the block count has a lift. The row correction in one distinguished
block enforces the prescribed total without changing any block parity. -/
theorem lift_even [Nonempty A] [Nonempty J] (w : Joined A B) (even : (∑i,w i)=0) :
    ∃ v : Word A B, collapse v=w ∧ ∀j,(∑i,v j i)=0 := by
  let a0 := Classical.choice (inferInstance : Nonempty A)
  let j0 := Classical.choice (inferInstance : Nonempty J)
  let weight (j : J) := ∑b,w (.inr ⟨j,b⟩)
  let row (j : J) (a : A) := if a=a0 then weight j else 0
  let corr (a : A) := w (.inl a) - ∑j,row j a
  have sums : (∑a,w (.inl a)) = ∑j,weight j := by
    apply bit_eq_of_add_zero
    simpa only [Fintype.sum_sum_type,Fintype.sum_sigma,weight] using even
  have zero : ∑a,corr a=0 := by
    simp only [corr,sum_sub_distrib]
    rw [sum_comm (s:=(univ : Finset A)) (f:=fun a j=>row j a)]
    simp [row,sums]
  let v : Word A B := fun j=>Sum.elim (fun a=>row j a+(if j=j0 then corr a else 0)) (fun b=>w (.inr ⟨j,b⟩))
  refine ⟨v,?_,?_⟩
  · funext c
    cases c with
    | inl a => simp [collapse,v,sum_add_distrib,corr]
    | inr c => rfl
  · intro j
    rw [Fintype.sum_sum_type]
    simp only [v,Sum.elim_inl,Sum.elim_inr,sum_add_distrib]
    by_cases chosen : j=j0
    · subst j; simpa [row,zero,weight] using bit_add_self (weight j0)
    · simpa [row,chosen,weight] using bit_add_self (weight j)

/-- Invariance on each compatible target profile determines the uniform law, including its normalizing factor. -/
theorem exact_of_invariance {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U] (P : Law (U→Bit))
    (off : ∀x,(∑i,x i)≠0 → P.mass x=0)
    (equal : ∀x y,(∑i,x i)=0 → (∑i,y i)=0 → P.mass x=P.mass y) : FixedParity P 0 := by
  let Q := fixedLaw (I:=U) 0
  have id (x y : U→Bit) : P.mass x*Q.mass y=Q.mass x*P.mass y := by
    rw [show Q.mass x=_ from fixedLaw_exact 0 x,show Q.mass y=_ from fixedLaw_exact 0 y]
    by_cases hx : (∑i,x i)=0 <;> by_cases hy : (∑i,y i)=0
    · simp only [hx,hy,if_true,equal x y hx hy,mul_comm]
    · simp [hy,off y hy]
    · simp [hx,off x hx]
    · simp [hx,hy,off x hx]
  have same : P=Q := Law.ext_mass (fun x=>by
    have h := sum_congr (s₁:=univ) rfl (fun y _=>id x y)
    simpa only [←mul_sum,Q.total,P.total,mul_one] using h)
  rw [same]
  exact fixedLaw_exact 0

end
end EvenDegeneracy.Random.BlockParity
