import ConvexHoles.Intrinsic.SequenceFromFunctionField
import ConvexHoles.Intrinsic.Places
import ConvexHoles.TowerOverRational
import ConvexHoles.BinaryPlaces
namespace ConvexHoles.Tower
open FunctionField Module
open scoped Classical WithZero Polynomial RatFunc
noncomputable section

instance fullBinaryConstants (n : ℕ) : FunctionField.IsFullConstantField BitField (level n).carrier where
  algebraic_mem x hx := by
    rcases level_full_constants n hx.isIntegral with h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩

private theorem rank_of_residue_card {K : Type*} [Field K] [Algebra BitField K]
    (P : Place BitField K) (e : ℕ) (h : Nat.card P.residueField=2^e) : P.degree=e := by
  letI : Finite P.residueField := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero _ (by decide))
  have eq := Module.natCard_eq_pow_finrank (K:=BitField) (V:=P.residueField)
  rw [Nat.card_zmod,h] at eq
  exact (pow_right_injective₀ (by decide : 0<(2:ℕ)) (by decide)) eq.symm

/-- Select s of the actual degree-two places and apply the intrinsic
Riemann–Roch construction. Its binary quality is exactly g+s. -/
theorem tower_sequences_genus (k s : ℕ) (hs : 2≤s) (room : s≤3*2^k) :
    ∃ X : BinaryExpansion s,ExactSequence X (FunctionField.genus BitField (level (k+1)).carrier+s) := by
  let K := (level (k+1)).carrier
  let Q : Place BitField K := intrinsicPlace (level (k+1)).infinity (infinity_onto _)
  have qdeg : Q.degree=1 := rank_of_residue_card Q 1 (by simpa [Q,intrinsicPlace] using infinity_residue_card (k+1))
  obtain ⟨v,inj,card,places⟩ := normalized_quadratic_places k
  letI : Fintype (Branch k) := Fintype.ofFinite _
  let emb : Fin s ↪ Branch k := (Fin.castLEEmb (show s≤Fintype.card (Branch k) by
    rwa [←Nat.card_eq_fintype_card,card])).trans (Fintype.equivFin (Branch k)).symm.toEmbedding
  let S (i : Fin s) : Place BitField K := intrinsicPlace (v (emb i)) (places (emb i)).1
  have deg (i : Fin s) : (S i).degree=2 := by
    apply rank_of_residue_card
    obtain ⟨e⟩ := (places (emb i)).2.2.2.1
    change Nat.card (IsLocalRing.ResidueField (v (emb i)).valuationSubring)=_
    rw [Nat.card_congr e.toEquiv,GaloisField.card 2 2 (by decide)]
  have natInj : Function.Injective S := by
    intro i j h
    exact emb.injective (inj (congrArg Place.toValuationSubring h))
  have away (i : Fin s) : S i≠Q := fun h =>
    (places (emb i)).2.2.1 (congrArg Place.toValuationSubring h)
  have basis (i : Fin s) : Nonempty (Constants ≃ₗ[BitField] (Fin (S i).degree → BitField)) := by
    apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    have rank : finrank BitField Constants=2 := GaloisField.finrank 2 (by decide)
    rw [rank,Module.finrank_pi,deg]
    simp
  let c (i : Fin s) := (places (emb i)).2.2.2.2.choose
  obtain ⟨X,good⟩ := sequence_of_intrinsic_places hs Q qdeg S natInj away
    (fun i => by rw [deg]; decide) (fun i => (basis i).some) c (by
      intro i a x integral
      rw [show (S i).valuation=v (emb i) from intrinsicPlace_valuation ..] at integral ⊢
      exact (places (emb i)).2.2.2.2.choose_spec x integral a)
  exact ⟨X,by simpa [deg] using good⟩

end
end ConvexHoles.Tower
