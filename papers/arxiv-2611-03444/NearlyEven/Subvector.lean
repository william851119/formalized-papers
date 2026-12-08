import NearlyEven.BlockEvents
import NearlyEven.ConditionalBits

namespace NearlyEven
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem restrict_expectation (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I)
    (f : (↥T→Bit)→ℝ) :
    (∑ω,(bitPi θ lo hi).mass ω * f (fun i:↥T=>ω i)) =
      ∑u,(bitPi (fun i:↥T=>θ i) (fun i=>lo i) (fun i=>hi i)).mass u*f u := by
  rw [bitPi_split _ _ _ T]
  have eq (u : ↥T→Bit) (v : {j : I // j∉T}→Bit) : (fun i:↥T=>merge T u v i)=u :=
    funext (merge_inside T u v)
  simp only [eq,←sum_mul,Law.total,one_mul]

theorem subvector_expectation (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (e : K ↪ I)
    (f : (K→Bit)→ℝ) :
    (∑ω,(bitPi θ lo hi).mass ω*f (fun k=>ω (e k))) =
      ∑v,(bitPi (fun k=>θ (e k)) (fun k=>lo (e k)) (fun k=>hi (e k))).mass v*f v := by
  let T := univ.map e
  let eqv : K ≃ ↥T := Equiv.ofBijective (fun k=>⟨e k,mem_map.mpr ⟨k,mem_univ _,rfl⟩⟩) (by
    constructor
    · intro a b h; exact e.injective (congrArg Subtype.val h)
    · rintro ⟨z,hz⟩; obtain ⟨k,_,rfl⟩ := mem_map.mp hz; exact ⟨k,rfl⟩)
  exact (restrict_expectation θ lo hi T (fun w=>f (fun k=>w (eqv k)))).trans
    (bitPi_reindex eqv (fun i:↥T=>θ i) (fun i=>lo i) (fun i=>hi i) f)

/-- The probability of an event on T is unchanged by arbitrary rates
on the ignored coordinates. -/
theorem prob_congr_rates {θ ψ : I→ℝ} (lθ : ∀i,0≤θ i) (hθ : ∀i,θ i≤1)
    (lψ : ∀i,0≤ψ i) (hψ : ∀i,ψ i≤1) (T : Finset I) (E : (I→Bit)→Prop)
    (dep : Depends T E) (rates : ∀i∈T,θ i=ψ i) :
    prob (bitPi θ lθ hθ) E = prob (bitPi ψ lψ hψ) E := by
  let F (u : ↥T→Bit) := E (merge T u (fun _=>0))
  have eq (ω : I→Bit) : E ω ↔ F (fun i=>ω i) := dep _ _ (fun i hi=>by simp [merge,hi])
  rw [prob_indicator,prob_indicator]
  simp only [eq]
  rw [restrict_expectation θ lθ hθ T (fun u=>if F u then 1 else 0),
    restrict_expectation ψ lψ hψ T (fun u=>if F u then 1 else 0)]
  apply sum_congr rfl
  intro u _
  congr 1
  exact prod_congr rfl (fun i _=>congrArg (fun p=>bitMass p (u i)) (rates i i.property))

end
end NearlyEven
