import KKEntropy.Shearer
import KKEntropy.Independence

namespace KKEntropy
open CliquePowers.Entropy Finset Real
noncomputable section
variable {Ω X Y Z : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z]

/-- Definition 2.6: conditional entropy in bits, averaged over observations,
including observations of zero probability. -/
theorem definition2_6 (P : Law Ω) (x : Ω→X) (y : Ω→Y) :
    given P x y/log 2 = ∑ b,(push P y).mass b*(givenAt P x y b/log 2) := by
  rw [given_eq_average,div_eq_mul_inv,sum_mul]
  simp only [div_eq_mul_inv,mul_assoc]

/-- Proposition 2.7 for a pair. The heterogeneous list version is
`CliquePowers.Entropy.proposition6_general`. -/
theorem proposition2_7 (P : Law Ω) (x : Ω→X) (y : Ω→Y) :
    bits (push P (fun a => (x a,y a)))=bits (push P y)+given P x y/log 2 := by
  have eq := nats_fibers P (fun a => (x a,y a)) (fun a => (y a,x a))
    (by intro a b; simp only [Prod.mk.injEq,and_comm])
  simp only [bits,given,eq]
  ring

/-- Proposition 2.8 in its conditional subadditivity form. -/
theorem conditional_subadditive (P : Law Ω) (x : Ω→X) (y : Ω→Y) (z : Ω→Z) :
    given P (fun a => (x a,y a)) z ≤ given P x z + given P y z := by
  have eq := nats_fibers P (fun a => (z a,(x a,y a))) (fun a => ((z a,x a),y a))
    (by intro a b; simp only [Prod.mk.injEq,and_assoc])
  have bound := proposition2_8 P z x y
  unfold given at *
  rw [eq]
  linarith

/-- The base-two expression from Theorem 2.4. -/
theorem shearer_bits {n : ℕ} {V : Fin n→Type*} [∀ i,Fintype (V i)] {J : Type*}
    [Fintype J] (P : Law Ω) (x : Ω→∀ i,V i) (S : J→Finset (Fin n)) (k : ℕ)
    (cover : ∀ i, k≤(univ.filter (fun j => i∈S j)).card) :
    (k:ℝ)*bits (push P x) ≤ ∑ j,bits (push P (fun a (i : S j) => x a i)) := by
  have h := div_le_div_of_nonneg_right (theorem2_4 P x S k cover) (log_pos (by norm_num : (1:ℝ)<2)).le
  simpa only [bits,restrictedH,div_eq_mul_inv,sum_mul,mul_assoc] using h

end
end KKEntropy
