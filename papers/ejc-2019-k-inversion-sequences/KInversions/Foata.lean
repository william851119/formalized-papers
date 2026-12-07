import KInversions.FoataWord

namespace KInversions
open Finset Equiv.Perm
noncomputable section
variable {n : ℕ}

/-- The permutation statistic from equation (1). -/
def excedanceSet (σ : Equiv.Perm (Fin n)) : Finset (Fin n) := univ.filter (fun x => x<σ x)

/-- One representative per cycle, including each fixed point as a cycle of length one. -/
def cycleMinima (σ : Equiv.Perm (Fin n)) : Finset (Fin n) := univ.filter (fun x => Foata.first σ x=x)

def cycleCount (σ : Equiv.Perm (Fin n)) : ℕ := (cycleMinima σ).card

/-- The minima are in bijection with the actual equivalence classes of
`Equiv.Perm.SameCycle`. -/
def orbitMinimumEquiv (σ : Equiv.Perm (Fin n)) :
    Quotient (SameCycle.setoid σ) ≃ cycleMinima σ := by
  classical
  let minimum (x : Fin n) : cycleMinima σ :=
    ⟨Foata.first σ x,by simp [cycleMinima]⟩
  refine {
    toFun := Quotient.lift minimum (fun _ _ h => Subtype.ext (Foata.first_eq h))
    invFun := fun z => Quotient.mk (SameCycle.setoid σ) z.val
    left_inv := ?_
    right_inv := ?_ }
  · intro z
    induction z using Quotient.inductionOn with
    | _ x => exact Quotient.sound (Foata.first_mem σ x)
  · rintro ⟨x,hx⟩
    exact Subtype.ext (mem_filter.mp hx).2

/-- The fundamental transformation as used between equations (1) and (2).
Foata and Schützenberger, *Théorie géométrique des polynômes eulériens*
(1970), [arXiv reissue](https://arxiv.org/abs/math/0508232). -/
def foataEquiv (n : ℕ) : Equiv.Perm (Equiv.Perm (Fin n)) :=
  Equiv.ofBijective Foata.word (Finite.injective_iff_bijective.mp Foata.word_injective)

theorem foata_inverse_step (π : Equiv.Perm (Fin n)) (x : Fin n) :
    (foataEquiv n).symm π x=Foata.closeStep π x := by
  obtain ⟨σ,rfl⟩ := (foataEquiv n).surjective π
  rw [Equiv.symm_apply_apply]
  exact (Foata.close_word σ x).symm

theorem foata_asc_card (σ : Equiv.Perm (Fin n)) :
    (permAscSet (foataEquiv n σ)).card=(excedanceSet σ).card := by
  let π := Foata.word σ
  have image : (permAscSet π).image π=excedanceSet σ := by
    ext x
    have rel := Foata.close_rise π x
    rw [show Foata.closeStep π x=σ x from Foata.close_word _ _] at rel
    simp only [mem_image,excedanceSet,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact rel.mpr (by simpa using hj)
    · intro h; exact ⟨π.symm x,rel.mp h,π.apply_symm_apply x⟩
  exact (card_image_of_injective _ π.injective).symm.trans (congrArg Finset.card image)

theorem foata_leftMin_card (σ : Equiv.Perm (Fin n)) :
    (leftMinSet (foataEquiv n σ)).card=cycleCount σ := by
  let π := Foata.word σ
  have image : (leftMinSet π).image π=cycleMinima σ := by
    ext x
    have rel : LeftMin π (π.symm x) ↔ Foata.first σ x=x := by
      rw [leftMin_iff_head,π.apply_symm_apply]
      change x=headOfValue π x ↔ _
      rw [show headOfValue π x=Foata.first σ x from Foata.word_head _ _]
      exact eq_comm
    simp only [mem_image,cycleMinima,mem_filter,mem_univ,true_and,mem_leftMinSet]
    constructor
    · rintro ⟨j,hj,rfl⟩; exact rel.mp (by simpa using hj)
    · intro h; exact ⟨π.symm x,rel.mpr h,π.apply_symm_apply x⟩
  exact (card_image_of_injective _ π.injective).symm.trans (congrArg Finset.card image)

/-- Equality of the weighted sums used in equations (1) and (2). -/
theorem foata_weighted_sum {R : Type*} [CommSemiring R] (n k : ℕ) (x : R) :
    (∑ σ : Equiv.Perm (Fin n), x^(excedanceSet σ).card*(k:R)^(n-cycleCount σ)) =
      ∑ π : Equiv.Perm (Fin n), x^(permAscSet π).card*(k:R)^(n-(leftMinSet π).card) := by
  calc _ = ∑ σ : Equiv.Perm (Fin n), x^(permAscSet (foataEquiv n σ)).card*
              (k:R)^(n-(leftMinSet (foataEquiv n σ)).card) := by
          simp only [foata_asc_card,foata_leftMin_card]
       _ = _ := Equiv.sum_comp (foataEquiv n) (fun π => x^(permAscSet π).card*(k:R)^(n-(leftMinSet π).card))

end
end KInversions
