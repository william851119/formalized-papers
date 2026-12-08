import BrownErdosSos.AlteredSeed
import BrownErdosSos.PackingOverlap

namespace BrownErdosSos.Alteration
open Finset Packing
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N r t a b : ℕ}

/-- Pull a small tight configuration and a t-set covered by it back to one
surviving copy. Its covered t-set was either reserved already or dangerous. -/
theorem single_tight_reserved (S : Seed V r t) (M : Finset (Transversal V N)) (live : M.Nonempty)
    (f : M) {H : Graph (ground M)} (sub : H⊆relabel (intoGround M f) S.E)
    (tight : Tight H (r-t) t) (small : H.card≤b+2) {z : Finset (ground M)}
    (size : z.card=t) (covered : z⊆vertices H) : z∈(alteredSeed S b M live).J := by
  obtain ⟨A,subA,rfl⟩ := subset_relabel sub
  rw [vertices_relabel] at covered
  obtain ⟨p,hp,rfl⟩ := map_subset_lift covered
  have sizeP : p.card=t := by simpa using size
  by_cases already : p∈S.J
  · exact mem_union_left _ ((copies_mem ..).mpr ⟨f,mem_map.mpr ⟨p,already,rfl⟩⟩)
  · apply mem_union_right
    apply (copies_mem ..).mpr
    refine ⟨f,mem_map.mpr ⟨p,(mem_dangerous S b p).mpr ⟨sizeP,already,?_⟩,rfl⟩⟩
    by_contra! large
    have tightA : Tight A (r-t) t := by
      refine ⟨card_pos.mp (by simpa using card_pos.mpr tight.1),?_⟩
      simpa [vertices_relabel] using tight.2
    exact ((lt_mu_iff ..).mp large A subA tightA hp).not_ge (by simpa using small)

/-- Consequences of excluding the supercritical and exact conflicts, for
subgraphs meeting more than one copy. -/
def MixedBounds (S : Seed V r t) (M : Finset (Transversal V N)) (a b : ℕ) : Prop :=
  ∀H⊆copies M S.E,H.Nonempty → H.card≤a →
    (¬∃ f : M,H⊆relabel (intoGround M f) S.E) →
    (r-t)*H.card+t≤(vertices H).card ∧
      ((vertices H).card=(r-t)*H.card+t → Even H.card ∧ b+2<H.card)

theorem altered_friendly (S : Seed V r t) (ht : 0<t) (old : Friendly S a b)
    (width : b+2≤a) (M : Finset (Transversal V N)) (live : M.Nonempty) (mixed : MixedBounds S M a b) :
    Friendly (alteredSeed S b M live) a (b+2) := by
  refine ⟨?_,?_,?_⟩
  · intro l lo hi H sub count
    by_cases single : ∃ f : M,H⊆relabel (intoGround M f) S.E
    · obtain ⟨f,hf⟩ := single
      exact free_relabel _ (old.sparse l lo hi) H hf count
    · have bound := (mixed H sub (card_pos.mp (by omega)) (by omega) single).1
      rw [count] at bound
      omega
  · intro l lo hi odd H sub count
    by_cases single : ∃ f : M,H⊆relabel (intoGround M f) S.E
    · obtain ⟨f,hf⟩ := single
      exact free_relabel _ (old.oddFree l lo hi odd) H hf count
    · obtain ⟨bound,eq⟩ := mixed H sub (card_pos.mp (by omega)) (by omega) single
      rw [count] at bound eq
      apply lt_of_le_of_ne bound
      intro h
      obtain ⟨i,hi⟩ := (eq h.symm).1
      obtain ⟨j,hj⟩ := odd
      omega
  · intro z size outside
    apply (lt_mu_iff ..).mpr
    intro H sub tight covered
    by_contra! small
    by_cases single : ∃ f : M,H⊆relabel (intoGround M f) S.E
    · obtain ⟨f,hf⟩ := single
      exact outside (single_tight_reserved S M live f hf tight small size covered)
    · obtain ⟨bound,eq⟩ := mixed H sub tight.1 (small.trans width) single
      exact ((eq (le_antisymm tight.2 bound)).2).not_ge small

end
end BrownErdosSos.Alteration
