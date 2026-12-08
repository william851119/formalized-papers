import HypergraphJoints.Conditional
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.Powerset

namespace HypergraphJoints.Sharp
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A permutation sends either one of two equally large subsets to the other. -/
theorem permutes_layer (s t : Finset Y) (card : s.card = t.card) :
    ∃ a : Equiv.Perm Y, s.map a.toEmbedding = t := by
  let F : ↥s ≃ ↥t := Fintype.equivOfCardEq (by simpa)
  let B : {y : Y // y ∉ s} ≃ {y : Y // y ∉ t} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl,card])
  let a := (Equiv.sumCompl (· ∈ s)).symm.trans ((F.sumCongr B).trans (Equiv.sumCompl (· ∈ t)))
  have inside (x : Y) (hx : x ∈ s) : a x = (F ⟨x,hx⟩).val := by
    simp [a,Equiv.sumCompl_symm_apply_of_pos hx]
  refine ⟨a, ?_⟩
  ext y
  constructor
  · rintro hy
    obtain ⟨z,hz,h⟩ := mem_map.mp hy
    rw [←h]
    change a z ∈ t
    rw [inside z hz]
    exact (F _).property
  · intro hy
    let z := F.symm ⟨y,hy⟩
    exact mem_map.mpr ⟨z.val,z.property,(inside _ z.property).trans (congrArg Subtype.val (F.apply_symm_apply _))⟩

variable [DecidableEq X] [DecidableEq Y]

def randomBijection [Nonempty (X ≃ Y)] : Law (X ≃ Y) := uniform univ univ_nonempty

/-- Under a uniform random bijection, a specified subset has the same probability
of being sent to either of two target subsets of the same size. -/
theorem map_equiprobable [Nonempty (X ≃ Y)] (s : Finset X) (t u : Finset Y)
    (same : t.card = u.card) :
    (push (randomBijection (X := X) (Y := Y)) (fun a => s.map a.toEmbedding)).mass t =
      (push randomBijection (fun a : X ≃ Y => s.map a.toEmbedding)).mass u := by
  obtain ⟨p,hp⟩ := permutes_layer t u same
  let right : (X ≃ Y) ≃ (X ≃ Y) := ⟨fun a => a.trans p, fun a => a.trans p.symm,
    fun a => by ext x; simp, fun a => by ext x; simp⟩
  have equiv (a : X ≃ Y) : s.map (right a).toEmbedding = u ↔ s.map a.toEmbedding = t := by
    rw [←hp]
    change s.map (a.toEmbedding.trans p.toEmbedding) = t.map p.toEmbedding ↔ _
    rw [←Finset.map_map, Finset.map_inj]
  rw [push_mass, push_mass]
  nth_rw 2 [←right.sum_comp]
  apply sum_congr rfl
  intro a _
  simp only [randomBijection,uniform_mass,mem_univ,if_true,card_univ,equiv]

end
end HypergraphJoints.Sharp
