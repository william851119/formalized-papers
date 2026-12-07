import UniformWitnesses.Basic
import SmallVC.StarObservations

namespace UniformWitnesses
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {d : ℕ} {F : Finset (Finset V)}

theorem witness_zero_iff : UniformWitness F 0 ↔ ∀ X∈F, ∀ Y∈F, (X∩Y).Nonempty := by
  constructor
  · intro hw X hx Y hy
    obtain ⟨B,hB,size⟩ := hw X hx
    rw [card_eq_zero.mp size] at hB
    exact nonempty_iff_ne_empty.mpr (hB.2 Y hy)
  · intro inter X hx
    exact ⟨∅,⟨empty_subset _,fun Y hy => (inter X hx Y hy).ne_empty⟩,card_empty⟩

theorem theorem1_2_bound [Fintype V] (un : Uniform F (d+1))
    (inter : ∀ X∈F, ∀ Y∈F, (X∩Y).Nonempty) (hn : 2*(d+1)≤Fintype.card V) :
    F.card≤(Fintype.card V-1).choose d := by
  letI : NeZero (Fintype.card V) := ⟨by omega⟩
  exact SmallVC.Katona.intersecting_bound un inter hn

/-- Conjecture 1.3 in the paper. -/
def conjecture1_3 := SmallVC.uniformWitnessConjecture

theorem star_attains {n d s : ℕ} (x : Fin n) (hs : s≤d) :
    Uniform (star x d) (d+1) ∧ UniformWitness (star x d) s ∧ (star x d).card=(n-1).choose d := by
  refine ⟨fun X hx => SmallVC.Polynomial.mem_layer.mp (mem_filter.mp hx).1,SmallVC.star_witness x hs,?_⟩
  simpa only [Fintype.card_fin] using SmallVC.Polynomial.fullStar_card x d

end
end UniformWitnesses
