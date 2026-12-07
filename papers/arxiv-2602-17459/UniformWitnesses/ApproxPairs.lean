import UniformWitnesses.Basic
import SmallVC.UpperStability
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace UniformWitnesses.System
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {d s : ℕ} (M : System V d s)

omit [Fintype V] in
theorem b1_card {B : Finset V} (hB : B∈M.B1) : B.card=s := by
  unfold B1 at hB
  exact M.witness_card (mem_filter.mp hB).1

theorem forbidden_count {B D : Finset V} (pair : (B,D)∈M.pairs) (hd : 2*s≤d)
    (space : 2*s+2≤Fintype.card V) :
    (Fintype.card V-2*s-2).choose (d-2*s) ≤ (M.forbidden B D).card := by
  obtain ⟨same,ne,hB,hD⟩ := mem_filter.mp pair
  obtain ⟨b,c⟩ := mem_product.mp same
  let ground := ((univ : Finset V).erase (M.center B)).erase (M.center D)
  have gc : ground.card=Fintype.card V-2 := by
    simp [ground,card_erase_of_mem,ne.symm]
    omega
  have sub : B∪D⊆ground := by
    intro x hx
    apply mem_erase.mpr
    constructor
    · rintro rfl
      exact (mem_union.mp hx).elim hD (M.center_notMem c)
    apply mem_erase.mpr
    constructor
    · rintro rfl
      exact (mem_union.mp hx).elim (M.center_notMem b) hB
    exact mem_univ _
  have bc : B.card=s := M.b1_card b
  have dc : D.card=s := M.b1_card c
  have size := card_union_le B D
  obtain ⟨S,bs,sg,sz⟩ := exists_subsuperset_card_eq sub (show (B∪D).card≤2*s by omega)
    (show 2*s≤ground.card by omega)
  let ext := (ground.powersetCard d).filter (S⊆·)
  have ec : ext.card=(Fintype.card V-2*s-2).choose (d-2*s) := by
    dsimp [ext]
    rw [card_filter_powersetCard_subset S ground d sg (by omega),gc,sz]
    congr 1
    omega
  rw [← ec]
  apply card_le_card
  intro T ht
  obtain ⟨t,st⟩ := mem_filter.mp ht
  obtain ⟨tg,tc⟩ := mem_powersetCard.mp t
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,tc⟩,bs.trans st,?_,?_⟩
  · intro hc
    exact (mem_erase.mp (mem_erase.mp (tg hc)).2).1 rfl
  · intro hc
    exact (mem_erase.mp (tg hc)).1 rfl

/-- Pair/forbidden-set incidence count, also for the restricted pairs of Lemma 2.14.
An ordered pair of s-subsets of a d-set may overlap. -/
theorem forbidden_incidence {P : Finset (Finset V × Finset V)} (valid : P⊆M.pairs)
    (hd : 2*s≤d) (space : 2*s+2≤Fintype.card V) :
    P.card*(Fintype.card V-2*s-2).choose (d-2*s) ≤
      (P.biUnion (fun p => M.forbidden p.1 p.2)).card*(d.choose s)^2 := by
  let U := P.biUnion (fun p => M.forbidden p.1 p.2)
  let rel (p : Finset V × Finset V) (E : Finset V) := E∈M.forbidden p.1 p.2
  apply card_mul_le_card_mul rel
  · intro p hp
    refine (M.forbidden_count (valid hp) hd space).trans (card_le_card ?_)
    intro E hE
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,hE⟩,hE⟩
  · intro E hE
    obtain ⟨p,_,he⟩ := mem_biUnion.mp hE
    have ec := (mem_powersetCard.mp (mem_filter.mp he).1).2
    have sub : P.bipartiteBelow rel E ⊆ E.powersetCard s ×ˢ E.powersetCard s := by
      rintro ⟨B,D⟩ h
      obtain ⟨hp,hr⟩ := mem_filter.mp h
      have BD := (mem_filter.mp hr).2.1
      obtain ⟨b,c⟩ := mem_product.mp (mem_filter.mp (valid hp)).1
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_union_left.trans BD,
        M.b1_card b⟩,mem_powersetCard.mpr ⟨subset_union_right.trans BD,
        M.b1_card c⟩⟩
    simpa [card_product,card_powersetCard,ec,pow_two] using card_le_card sub

theorem forbidden_incidence_power {P : Finset (Finset V × Finset V)} (valid : P⊆M.pairs)
    (hd : 2*s≤d) (space : 2*(d+1)≤Fintype.card V) :
    P.card * (Fintype.card V)^(d-2*s) ≤
      ((2^(d-2*s)*(d-2*s).factorial)*(d.choose s)^2) *
        (P.biUnion (fun p => M.forbidden p.1 p.2)).card := by
  have scale := SmallVC.pow_le_scaled_choose (n:=Fintype.card V) (k:=d-2*s)
    (m:=Fintype.card V-2*s-2) (t:=2) (by omega)
  have inc := M.forbidden_incidence valid hd (by omega)
  calc
    _ ≤ P.card * ((2^(d-2*s)*(d-2*s).factorial) * _) := Nat.mul_le_mul_left _ scale
    _ = (2^(d-2*s)*(d-2*s).factorial) * (P.card * _) := by ring
    _ ≤ (2^(d-2*s)*(d-2*s).factorial) * _ := Nat.mul_le_mul_left _ inc
    _ = _ := by ring

end
end UniformWitnesses.System
