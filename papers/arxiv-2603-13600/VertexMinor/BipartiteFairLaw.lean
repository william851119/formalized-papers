import VertexMinor.BipartiteFairMasks
import EvenDegeneracy.Random.Product
import EvenDegeneracy.Random.Events

namespace VertexMinor.Bipartite
open Finset Matrix CliquePowers.Entropy EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {r : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Host (I J : Type*) (r : ℕ) := ((I⊕Fin r)×(J⊕Fin r))→Bit
abbrev Input (I J : Type*) (r : ℕ) := (I×J→Bit) × (Fin r×Fin r→Bit) × Sample I J r

def assembleFair (A : I×J→Bit) (B : Fin r×Fin r→Bit) (z : Sample I J r) : Host I J r :=
  Function.uncurry (fullMatrix A z.2.1 z.2.2 (Matrix.of (Function.curry B)+diagonal z.1))

def drawEquiv (I J : Type*) (r : ℕ) : Input I J r ≃ Diag r × Host I J r where
  toFun w := (w.2.2.1,assembleFair w.1 w.2.1 w.2.2)
  invFun w := (fun z=>w.2 (.inl z.1,.inl z.2),
    fun z=>w.2 (.inr z.1,.inr z.2)-diagonal w.1 z.1 z.2,w.1,
    fun z=>w.2 (.inl z.1,.inr z.2),fun z=>w.2 (.inr z.2,.inl z.1))
  left_inv := by
    rintro ⟨A,B,x,X,Y⟩
    simp [assembleFair,fullMatrix,Function.uncurry,Function.curry]
  right_inv := by
    rintro ⟨x,H⟩
    apply Prod.ext
    · rfl
    funext z
    rcases z with ⟨i|i,j|j⟩ <;> simp [assembleFair,fullMatrix,Function.uncurry,Function.curry]

def inputLaw (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (r : ℕ) :=
  independentPair (fairBits (I×J)) (independentPair (fairBits (Fin r×Fin r)) (sampleLaw I J r))

private theorem mass_transport (z : Input I J r) :
    (independentPair (fairBits (Fin r)) (fairBits ((I⊕Fin r)×(J⊕Fin r)))).mass (drawEquiv I J r z)=
    (inputLaw I J r).mass z := by
  have eq : (Fintype.card (Diag r × Host I J r):ℝ)=Fintype.card (Input I J r) := by
    exact_mod_cast (Fintype.card_congr (drawEquiv I J r)).symm
  simp only [Input,Sample,Fintype.card_prod,Nat.cast_mul] at eq
  simp only [inputLaw,sampleLaw,independentPair,fairBits,Fair.half_mass]
  simp only [one_div]
  simpa only [mul_inv] using congrArg Inv.inv eq

/-- A fresh uniform diagonal can be exposed independently. Adding it to the
auxiliary block preserves the uniform law of the full bipartite adjacency matrix. -/
theorem fair_rect_expect (f : Host I J r→ℝ) :
    ∑ H,(fairBits ((I⊕Fin r)×(J⊕Fin r))).mass H*f H =
      ∑ A,(fairBits (I×J)).mass A*∑ B,(fairBits (Fin r×Fin r)).mass B*
        ∑ z,(sampleLaw I J r).mass z*f (assembleFair A B z) := by
  let P := independentPair (fairBits (Fin r)) (fairBits ((I⊕Fin r)×(J⊕Fin r)))
  calc _ = ∑ w : Diag r × Host I J r,P.mass w*f w.2 := by
           simp only [P,independentPair,Fintype.sum_prod_type,mul_assoc,←mul_sum,←sum_mul,Law.total,one_mul]
       _ = ∑ z : Input I J r,(inputLaw I J r).mass z*f (assembleFair z.1 z.2.1 z.2.2) := by
           rw [←(drawEquiv I J r).sum_comp (fun w=>P.mass w*f w.2)]
           exact sum_congr rfl (fun z _=>congrArg (·*f (assembleFair z.1 z.2.1 z.2.2)) (mass_transport z))
       _ = _ := by
           rw [Fintype.sum_prod_type]
           simp only [inputLaw,independentPair,Fintype.sum_prod_type,mul_sum,mul_assoc]

def Aligned (H : Host I J r) : Prop :=
  ∀ C : I×J→Bit, ∃ L : List (Fin r), Legal (Matrix.of (Function.curry H)) (fullPairs L) ∧
    ∀ i j,after (Matrix.of (Function.curry H)) (fullPairs L) (.inl i) (.inl j)=C (i,j)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem aligned_of_surjective (A : I×J→Bit) (B : Fin r×Fin r→Bit) (z : Sample I J r)
    (h : Function.Surjective (shifts (Matrix.of (Function.curry B)) z)) : Aligned (assembleFair A B z) := by
  intro C
  obtain ⟨S,hS⟩ := h (C-A)
  let B' := Matrix.of (Function.curry B)
  refine ⟨order B' S z.1,full_legal ..,fun i j=>?_⟩
  change after (fullMatrix A z.2.1 z.2.2 (B'+diagonal z.1)) (fullPairs (order B' S z.1)) (.inl i) (.inl j)=_
  rw [after_full]
  exact (congrArg (A (i,j)+·) (congrFun hS (i,j))).trans (add_sub_cancel ..)

theorem fair_aligned :
    prob (fairBits ((I⊕Fin r)×(J⊕Fin r))) (fun H=>¬Aligned H) ≤
      (2:ℝ)^(2*(Fintype.card I*Fintype.card J))*(7/8:ℝ)^r := by
  let err := (2:ℝ)^(2*(Fintype.card I*Fintype.card J))*(7/8:ℝ)^r
  rw [prob_indicator,fair_rect_expect]
  calc _ ≤ ∑ A,(fairBits (I×J)).mass A*∑ B,(fairBits (Fin r×Fin r)).mass B*err := by
           apply sum_le_sum
           intro A _
           apply mul_le_mul_of_nonneg_left _ ((fairBits _).nonneg A)
           apply sum_le_sum
           intro B _
           apply mul_le_mul_of_nonneg_left _ ((fairBits _).nonneg B)
           apply le_trans _ (shifts_failure (I:=I) (J:=J) (Matrix.of (Function.curry B)))
           rw [←prob_indicator]
           apply prob_mono
           exact fun z bad surj=>bad (aligned_of_surjective A B z surj)
       _ = _ := by rw [←sum_mul,Law.total,one_mul,←sum_mul,Law.total,one_mul]

end
end VertexMinor.Bipartite
