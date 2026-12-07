import AlmostNets.Irreducibles
import AlmostNets.RadixDegree

namespace AlmostNets
open Polynomial

/-- Choose the d distinct monic irreducible coordinate polynomials of the degree prescribed on p. 3. -/
theorem exists_coordinate_radices (q d : ℕ) [Fact q.Prime] (hd : 2≤d) :
    ∃ p : Fin d ↪ (ZMod q)[X], ∀ i, (p i).Monic ∧ Irreducible (p i) ∧
      (p i).natDegree=radixDegree q d := by
  classical
  let t := radixDegree q d
  have hq := (Fact.out (p := q.Prime)).two_le
  have t3 : 3≤t := (radix_degree_bounds q d hq hd).1
  have big := degree_supply q d hq hd
  change t*d + q^(t/2+1) ≤ q^t at big
  have count := coordinate_count q t (by omega)
  have enough : d≤(coordinatePolynomials q t).card := by
    have times : t*d ≤ t*(coordinatePolynomials q t).card := by omega
    exact Nat.le_of_mul_le_mul_left times (by omega)
  obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq enough
  let e : Fin d ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,card])).symm
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun i ↦ coordinate_spec q t _ (sub (e i).property)⟩

end AlmostNets
