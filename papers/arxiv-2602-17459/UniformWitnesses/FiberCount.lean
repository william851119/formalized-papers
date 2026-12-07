import UniformWitnesses.Injection
import Mathlib.Data.Nat.Choose.Bounds

namespace UniformWitnesses.System
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d s : ℕ} (M : System V d s)

omit [Fintype V] in
theorem witness_le {B : Finset V} (hB : B∈M.witnesses) : s≤d+1 := by
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hB
  have e := card_le_card (M.witness X hX).1.1
  rwa [(M.witness X hX).2,M.uniform X hX] at e

/-- Claim 2.3 with any common lower bound on the model sizes, in particular their minimum. -/
theorem claim2_3 {B : Finset V} {a : ℕ} (hB : B∈M.witnesses) (hn : 0<Fintype.card V)
    (lower : ∀ A∈(M.model B).cores, a≤A.card) :
    (M.members B).card ≤ modelBound d*(Fintype.card V)^(d+1-s-a) := by
  let n := Fintype.card V
  let extent (A : Finset V) := ((univ : Finset V).powersetCard (d+1)).filter (A∪B⊆·)
  have sub : M.members B ⊆ (M.model B).cores.biUnion extent := by
    intro X hX
    obtain ⟨hF,A,hA,sub⟩ := mem_filter.mp hX
    exact mem_biUnion.mpr ⟨A,hA,mem_filter.mpr ⟨mem_powersetCard_univ.mpr (M.uniform X hF),sub⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ A∈(M.model B).cores,(extent A).card := card_biUnion_le
    _ ≤ ∑ _A∈(M.model B).cores, n^(d+1-s-a) := by
      apply sum_le_sum
      intro A hA
      have cap := (M.model B).small A hA
      have low := lower A hA
      have size : (A∪B).card=A.card+s :=
        (card_union_of_disjoint ((M.model B).away A hA)).trans (by rw [M.witness_card hB])
      have hkle := M.witness_le hB
      unfold extent
      rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),card_univ,size]
      calc
        _ ≤ n.choose (d+1-(A.card+s)) := Nat.choose_le_choose _ (Nat.sub_le _ _)
        _ ≤ _ := Nat.choose_le_pow ..
        _ ≤ _ := Nat.pow_le_pow_right hn (by omega)
    _ ≤ _ := by simpa [n] using Nat.mul_le_mul_right (n^(d+1-s-a)) (M.model B).bounded

omit [Fintype V] in
theorem core_nonempty {B A : Finset V} (hA : A∈(M.model B).cores) : A.Nonempty :=
  ((M.model B).intersects A hA A hA).mono inter_subset_left

omit [Fintype V] in
theorem large_core {B A : Finset V} (hB : B∈M.large) (hA : A∈(M.model B).cores) : 2≤A.card := by
  classical
  have hpos := card_pos.mpr (M.core_nonempty hA)
  by_contra! bad
  obtain ⟨x,eq⟩ := card_eq_one.mp (by omega : A.card=1)
  exact (mem_sdiff.mp hB).2 (mem_filter.mpr ⟨(mem_sdiff.mp hB).1,x,eq ▸ hA⟩)

theorem witness_count : M.witnesses.card ≤ (Fintype.card V).choose s := by
  rw [← card_univ (α:=V), ← card_powersetCard]
  exact card_le_card fun B hB => mem_powersetCard_univ.mpr (M.witness_card hB)

/-- Claim 2.6. The number of members covered by models of minimum size two. -/
theorem claim2_6 (hn : 0<Fintype.card V) (hs : s≤d-1) :
    M.Flarge.card≤modelBound d*(Fintype.card V)^(d-1) := by
  let n := Fintype.card V
  have hw : M.large.card≤n^s := (card_le_card (sdiff_subset : M.large⊆M.witnesses)).trans
    (M.witness_count.trans (Nat.choose_le_pow ..))
  calc
    _ ≤ ∑ B∈M.large,(M.members B).card := card_biUnion_le
    _ ≤ ∑ _B∈M.large,modelBound d*n^(d+1-s-2) := by
      apply sum_le_sum
      intro B hB
      exact M.claim2_3 (mem_sdiff.mp hB).1 hn (fun _ => M.large_core hB)
    _ ≤ n^s*(modelBound d*n^(d+1-s-2)) := by simpa [n] using Nat.mul_le_mul_right _ hw
    _ = _ := by
      rw [show n^s*(modelBound d*n^(d+1-s-2))=modelBound d*(n^s*n^(d+1-s-2)) by ac_rfl,
        ←pow_add,show s+(d+1-s-2)=d-1 by omega]

end
end UniformWitnesses.System
