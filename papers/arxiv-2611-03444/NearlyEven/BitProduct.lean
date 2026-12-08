import EvenDegeneracy.Random.Product
import EvenDegeneracy.Random.GraphLaw

namespace NearlyEven
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section

abbrev Coord (V : Type*) := Pair V ⊕ V

/-- Product of independent, not necessarily identically distributed Bernoulli bits. -/
def bitPi {I : Type*} [Fintype I] [DecidableEq I] (θ : I → ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) : Law (I → Bit) where
  mass ω := ∏ i,bitMass (θ i) (ω i)
  nonneg ω := prod_nonneg (fun i _ => by
    dsimp [bitMass]; split <;> first | exact sub_nonneg.mpr (hi i) | exact lo i)
  total := by rw [←Fintype.prod_sum]; simp [bitMass_sum]

theorem bitPi_split {I : Type*} [Fintype I] [DecidableEq I] (θ : I → ℝ) (lo : ∀i,0≤θ i)
    (hi : ∀i,θ i≤1) (T : Finset I) (f : (I→Bit)→ℝ) :
    (∑ ω,(bitPi θ lo hi).mass ω * f ω) =
      ∑ v,(bitPi (fun i : {i : I // i∉T} => θ i) (fun i=>lo i) (fun i=>hi i)).mass v *
      ∑ u,(bitPi (fun i : ↥T => θ i) (fun i=>lo i) (fun i=>hi i)).mass u * f (merge T u v) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : I=>i∈T) (fun _=>Bit)
  rw [←e.symm.sum_comp (fun ω=>(bitPi θ lo hi).mass ω*f ω),Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  change (∏i,bitMass (θ i) (merge T u v i))*f (merge T u v) = _
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun i=>i∈T) (fun i=>bitMass (θ i) (merge T u v i)),
    show Subtype.fintype (fun i=>i∈T)=Finset.Subtype.fintype T from Subsingleton.elim ..]
  have out (i : {i : I // i∉T}) : merge T u v i.val=v i := merge_outside ..
  simp only [merge_inside,out,bitPi]
  ring

def flipRate (p : ℝ) (b : Bit) : ℝ := if b=0 then p else 1-p

theorem bitMass_flip (p : ℝ) (b u : Bit) : bitMass (flipRate p b) u = bitMass p (u+b) := by
  rcases bit_cases b with rfl|rfl <;> rcases bit_cases u with rfl|rfl <;>
    simp [bitMass,flipRate,show (1:Bit)+1=0 from rfl]

theorem bitPi_reindex {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : J ≃ I)
    (θ : I → ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (f : (J→Bit)→ℝ) :
    (∑ω,(bitPi θ lo hi).mass ω * f (fun j=>ω (e j))) =
    ∑w,(bitPi (fun j=>θ (e j)) (fun j=>lo (e j)) (fun j=>hi (e j))).mass w * f w := by
  let eqv : (I→Bit) ≃ (J→Bit) := Equiv.arrowCongr e.symm (Equiv.refl _)
  rw [←eqv.sum_comp (fun w=>(bitPi (fun j=>θ (e j)) (fun j=>lo _) (fun j=>hi _)).mass w * f w)]
  apply sum_congr rfl
  intro ω _
  congr 1
  exact (e.prod_comp (fun i=>bitMass (θ i) (ω i))).symm

end
end NearlyEven
