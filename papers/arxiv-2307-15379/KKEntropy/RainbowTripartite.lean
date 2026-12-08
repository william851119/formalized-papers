import KKEntropy.RainbowUniform
import KKEntropy.Sample

namespace KKEntropy.Rainbow
open Finset CliquePowers.Entropy Real
open scoped Classical
noncomputable section

private abbrev Part (n : ℕ) := Fin n
private abbrev Triple (n : ℕ) := Part n × Part n × Part n

private def full {α : Type*} [Fintype α] [Nonempty α] := uniform (univ : Finset α) univ_nonempty

private theorem full_nats {α : Type*} [Fintype α] [Nonempty α] :
    nats (full (α := α))=log (Fintype.card α) := by
  classical
  simp [nats,full,uniform_mass,term,Real.log_inv,
    (Nat.cast_pos.mpr Fintype.card_pos : 0<(Fintype.card α:ℝ)).ne']

private theorem first_two (n : ℕ) [NeZero n] :
    push (full (α := Triple n)) (fun p => (p.1,p.2.1))=full := by
  classical
  apply Law.ext_mass
  rintro ⟨i,j⟩
  simp [push_mass,full,Fintype.sum_prod_type,uniform_mass,ite_and,mul_inv_rev]
  rw [sum_comm]
  simp
  field_simp

private theorem last_two (n : ℕ) [NeZero n] :
    push (full (α := Triple n)) (fun p => p.2)=full := by
  classical
  apply Law.ext_mass
  rintro ⟨i,j⟩
  simp [push_mass,full,Fintype.sum_prod_type,uniform_mass,mul_inv_rev]
  field_simp

private theorem outer_two (n : ℕ) [NeZero n] :
    push (full (α := Triple n)) (fun p => (p.1,p.2.2))=full := by
  classical
  apply Law.ext_mass
  rintro ⟨i,j⟩
  simp [push_mass,full,Fintype.sum_prod_type,uniform_mass,ite_and,mul_inv_rev]
  field_simp

/-- Page 5. A uniform rainbow triangle in the balanced tripartite blowup is
one independently uniform choice from each part. The three ordered two-part
faces attain equality in Shearer's inequality. -/
theorem tripartite_shearer (n : ℕ) [NeZero n] :
    let P := uniform (univ : Finset (Fin n × Fin n × Fin n)) univ_nonempty
    2*nats P =
      nats (push P (fun p => (p.1,p.2.1))) + nats (push P Prod.snd) +
      nats (push P (fun p => (p.1,p.2.2))) := by
  change 2*nats (full (α := Triple n)) = nats (push (full (α := Triple n)) (fun p => (p.1,p.2.1))) +
    nats (push (full (α := Triple n)) Prod.snd) + nats (push (full (α := Triple n)) (fun p => (p.1,p.2.2)))
  rw [first_two n,last_two n,outer_two n]
  simp [full_nats,Triple,Part,Real.log_mul,NeZero.ne n]
  ring

/-- The unordered red edge uniquely determines the two labelled endpoints,
since they lie in distinct parts. -/
theorem tripartite_red_oriented (n : ℕ) : Function.Injective
    (fun p : Fin n × Fin n => ({((0:Fin 3),p.1),((1:Fin 3),p.2)} : Finset (Fin 3 × Fin n))) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  change ({((0:Fin 3),a),((1:Fin 3),b)} : Finset _)={((0:Fin 3),c),((1:Fin 3),d)} at eq
  have ha : ((0:Fin 3),a) ∈ ({((0:Fin 3),c),((1:Fin 3),d)} : Finset _) := by rw [←eq]; simp
  have hb : ((1:Fin 3),b) ∈ ({((0:Fin 3),c),((1:Fin 3),d)} : Finset _) := by rw [←eq]; simp
  simp_all

end
end KKEntropy.Rainbow
