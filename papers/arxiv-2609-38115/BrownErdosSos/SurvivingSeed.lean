import BrownErdosSos.AlteredParts
import BrownErdosSos.AlteredFriendly
import BrownErdosSos.FriendlyIteration

namespace BrownErdosSos.Alteration
open Finset Packing
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {N r t a b : ℕ}

theorem survivors_mixed (S : Seed V r t) (tr : t<r) (ht : 0<t) (width : 2≤a)
    (M : Finset (Transversal V N)) (safe : ConflictFree S a b M) : MixedBounds S M a b := by
  intro H sub live small mixed
  have apart (f g : M) (ne : f≠g) := survivors_collision_free S width M safe ne
  obtain ⟨q,lo,cap,F,D,inj,kept,pieces,assembly⟩ :=
    mixed_parts S M (fun ne=>distinct_copies S tr M apart ne) H sub live mixed
  have cc : CollisionFree F t := by
    intro i j ne
    exact apart ⟨F i,kept i⟩ ⟨F j,kept j⟩ (fun eq=>ne (inj (congrArg Subtype.val eq)))
  have edges : (unionParts F D).card=H.card := by rw [assembly,card_relabel]
  have points : (vertices (unionParts F D)).card=(vertices H).card := by rw [assembly,vertices_relabel,card_map]
  have ok : ValidParts S F D a := ⟨cc,pieces,edges ▸ small⟩
  have upper := cap.trans small
  have forest := forest_of_no_recorded_cycle S F inj upper (fun z zlo zhi e c=>
    safe z zlo (zhi.trans upper) (F ∘ e) (fun i=>kept (e i)) _)
  constructor
  · by_contra! low
    exact safe q lo upper F kept (.inr (.inr (.inl D))) ⟨inj,lo,ok,by rw [points,edges]; omega⟩
  · intro exactSize
    have no : ¬((unionParts F D).card≤b+2 ∨ Odd (unionParts F D).card) := by
      intro wrong
      exact safe q lo upper F kept (.inr (.inr (.inr D))) ⟨inj,lo,ok,forest,by rwa [points,edges],wrong⟩
    rw [edges] at no
    exact ⟨Nat.not_odd_iff_even.mp (fun odd=>no (Or.inr odd)),lt_of_not_ge (fun size=>no (Or.inl size))⟩

/-- Realizations provided by the random alteration give the improved seed
of Lemma 3.8. The ground set is the union of vertices used by the surviving copies. -/
theorem seed_of_realization (S : Seed V r t) (tr : t<r) (ht : 0<t) (friendly : Friendly S a b)
    (width : b+2≤a) (η Λ : ℝ) (Λpos : 0<Λ)
    (ratio : S.ratio-η≤(S.E.card:ℝ)/(S.J.card+4*(dangerous S b).card/Λ))
    (ω : Finset (Atom (dangerous S b) N))
    (positive : (conflicts S a b (selected _ ω)).card<(selected _ ω).card)
    (few : (ω.toRight.card:ℝ)≤(4*(dangerous S b).card/Λ)*
      ((selected _ ω).card-(conflicts S a b (selected _ ω)).card : ℝ)) :
    FriendlyBound r t a (b+2) (S.ratio-η) := by
  classical
  obtain ⟨M,kept,budget,safe⟩ := delete_conflicts S a b (selected _ ω)
  have nz : M.Nonempty := card_pos.mp (by omega)
  let T := alteredSeed S b M nz
  have width' : 2≤a := by omega
  refine ⟨ground M,inferInstance,T,altered_friendly S ht friendly width M nz
    (survivors_mixed S tr ht width' M safe),ratio.trans ?_⟩
  obtain ⟨eq,cap⟩ := seed_sizes S tr b M nz ω kept (fun _ _ ne=>survivors_collision_free S width' M safe ne)
  have mpos : (0:ℝ)<M.card := by exact_mod_cast card_pos.mpr nz
  have jpos : (0:ℝ)<S.J.card := by exact_mod_cast card_pos.mpr (has_reserved S tr.le)
  have tjpos : (0:ℝ)<T.J.card := by exact_mod_cast card_pos.mpr (has_reserved T tr.le)
  let d : ℝ := 4*(dangerous S b).card/Λ
  have d0 : 0≤d := div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) Λpos.le
  have den : 0<(S.J.card:ℝ)+d := by linarith
  have cost : ((selected _ ω).card:ℝ)≤M.card+(conflicts S a b (selected _ ω)).card := by exact_mod_cast budget
  have support : (T.J.card:ℝ)≤M.card*S.J.card+ω.toRight.card := by exact_mod_cast cap
  have aux : (ω.toRight.card:ℝ)≤d*M.card := few.trans (mul_le_mul_of_nonneg_left (by linarith) d0)
  have all : (T.J.card:ℝ)≤M.card*((S.J.card:ℝ)+d) := by linarith only [support,aux]
  change (S.E.card:ℝ)/(S.J.card+d)≤(T.E.card:ℝ)/T.J.card
  apply (div_le_div_iff₀ den tjpos).mpr
  change T.E.card=M.card*S.E.card at eq
  rw [eq,Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_left all (Nat.cast_nonneg S.E.card : (0:ℝ)≤S.E.card)
  linarith only [h]

end
end BrownErdosSos.Alteration
