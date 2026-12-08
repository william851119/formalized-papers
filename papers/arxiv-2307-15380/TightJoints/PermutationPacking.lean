import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

namespace TightJoints.Extremizer
open Finset
open scoped Classical
noncomputable section
variable {U V : Type*} [Fintype U] [Fintype V] (A : Finset U) (B : Finset V)

/-- Once the image of a block is fixed, a permutation consists of its
restrictions to the block and to the remaining positions. -/
abbrev Fiber := {σ : U ≃ V // ∀ u, u ∈ A ↔ σ u ∈ B}

private abbrev Restrictions := (↥A ≃ ↥B) × ({u // u∉A} ≃ {v // v∉B})

private def restrict (σ : Fiber A B) : Restrictions A B :=
  (σ.val.subtypeEquiv σ.property, σ.val.subtypeEquiv (fun u => not_congr (σ.property u)))

omit [Fintype U] [Fintype V] in
private theorem restrict_injective : Function.Injective (restrict A B) := by
  intro σ τ eq
  apply Subtype.ext
  apply Equiv.ext
  intro u
  by_cases hu : u∈A
  · exact congrArg (fun p : Restrictions A B =>
      ((p.1 ⟨u,hu⟩ : B) : V)) eq
  · exact congrArg (fun p : Restrictions A B => (p.2 ⟨u,hu⟩).val) eq

omit [Fintype U] [Fintype V] in
private theorem restrict_surjective : Function.Surjective (restrict A B) := by
  intro p
  let σ := ((Equiv.sumCompl (·∈A)).symm.trans (p.1.sumCongr p.2)).trans
    (Equiv.sumCompl (·∈B))
  have inside (a : ↥A) : σ a = (p.1 a).val := by simp [σ]
  have outside (a : {u // u∉A}) : σ a = (p.2 a).val := by simp [σ]
  have sends (u : U) : u∈A ↔ σ u∈B := by
    by_cases hu : u∈A
    · rw [inside ⟨u,hu⟩]
      exact iff_of_true hu (p.1 ⟨u,hu⟩).property
    · rw [outside ⟨u,hu⟩]
      exact iff_of_false hu (p.2 ⟨u,hu⟩).property
  refine ⟨⟨σ,sends⟩,Prod.ext (Equiv.ext fun a => Subtype.ext (inside a))
    (Equiv.ext fun a => Subtype.ext (outside a))⟩

theorem fiber_card (σ : Fiber A B) :
    Fintype.card (Fiber A B) = A.card.factorial * (Fintype.card U-A.card).factorial := by
  rw [Fintype.card_congr (Equiv.ofBijective _ ⟨restrict_injective A B,restrict_surjective A B⟩),
    Fintype.card_prod,Fintype.card_equiv (restrict A B σ).1,Fintype.card_equiv (restrict A B σ).2,
    Fintype.card_subtype_compl]
  simp

/-- A copy number for the flat complementary to the block. Distinct
permutations using the same block image receive distinct copies. -/
def copyNumber (σ : Fiber A B) : Fin (A.card.factorial * (Fintype.card U-A.card).factorial) :=
  Fin.cast (fiber_card A B σ) (Fintype.equivFin _ σ)

theorem copyNumber_injective : Function.Injective (copyNumber A B) := by
  intro σ τ eq
  apply (Fintype.equivFin _).injective
  have h := congrArg Fin.val eq
  exact Fin.ext h

private def imageFiber (σ : U ≃ V) : Σ B : Finset V, Fiber A B :=
  ⟨A.map σ.toEmbedding,σ,fun _ => by simp⟩

private def labelFiber (f : Σ B : Finset V, Fiber A B) :=
  (f.1,copyNumber A f.1 f.2)

private theorem labelFiber_injective : Function.Injective (labelFiber (V:=V) A) := by
  rintro ⟨B,σ⟩ ⟨D,τ⟩ eq
  obtain rfl : B=D := congrArg Prod.fst eq
  obtain rfl : σ=τ := copyNumber_injective A B (congrArg Prod.snd eq)
  rfl

def imageCopy (σ : U ≃ V) := labelFiber A (imageFiber A σ)

theorem imageCopy_injective : Function.Injective (imageCopy (V:=V) A) := by
  intro σ τ eq
  exact congrArg (fun w : Σ B : Finset V, Fiber A B => w.2.val) (labelFiber_injective A eq)

@[simp] theorem imageCopy_fst (σ : U ≃ V) : (imageCopy A σ).1=A.map σ.toEmbedding := rfl

end
end TightJoints.Extremizer
