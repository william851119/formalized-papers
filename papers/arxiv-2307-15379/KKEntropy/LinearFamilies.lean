import KKEntropy.LinearSystem
import KKEntropy.Fibers

namespace KKEntropy.LinearSystem
open Finset Submodule Module
open scoped Classical
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [Fintype K] [Fintype V]
local notation "F" => system (K:=K) (V:=V)

theorem good_bag {d k : ℕ} {w : Fin k → Nonzero V} :
    (F d).good (bag w) ↔ finrank K (generated K (bag w))=k := by
  change (_=(bag w).card) ↔ _
  rw [card_bag]

theorem tuple_iff {d k : ℕ} {S : Submodule K V} {w : Fin k → Nonzero V} :
    w∈(F d).tuples (points S) k ↔ generated K (bag w)≤S ∧ finrank K (generated K (bag w))=k := by
  rw [Forbidding.mem_tuples,generated_le,good_bag]
  constructor
  · rintro ⟨hin,h⟩
    refine ⟨?_,h⟩
    intro x hx
    obtain ⟨i,rfl⟩ := mem_bag.mp hx
    exact mem_points.mp (hin i)
  · rintro ⟨hin,h⟩
    exact ⟨fun i => mem_points.mpr (hin _ (mem_bag.mpr ⟨i,rfl⟩)),h⟩

theorem span_eq_of_tuple {d k : ℕ} {S : Submodule K V} {w : Fin k → Nonzero V}
    (size : finrank K S=k) (mem : w∈(F d).tuples (points S) k) :
    generated K (bag w)=S := by
  obtain ⟨le,sz⟩ := tuple_iff.mp mem
  exact Submodule.eq_of_le_of_finrank_eq le (sz.trans size.symm)

def blocks (A : Finset (Submodule K V)) : Finset (Finset (Nonzero V)) := A.image points

theorem blocks_compatible (A : Finset (Submodule K V)) (d : ℕ) :
    ∀ S∈blocks A, (F d).Compatible S := by
  rintro _ h
  obtain ⟨S,_,rfl⟩ := mem_image.mp h
  exact compatible S d

theorem blocks_disjoint (A : Finset (Submodule K V)) {d k : ℕ}
    (uniform : ∀ S∈A, finrank K S=k) :
    (blocks A : Set (Finset (Nonzero V))).PairwiseDisjoint (fun S => (F d).tuples S k) := by
  intro S hS T hT ne
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hS
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hT
  apply disjoint_left.mpr
  intro w a b
  exact ne (congrArg points ((span_eq_of_tuple (uniform _ hs) a).symm.trans
    (span_eq_of_tuple (uniform _ ht) b)))

def basisCount (q k : ℕ) := ∏ i∈range k, (q^k-q^i)
def basisUnion (A : Finset (Submodule K V)) (d k : ℕ) :=
  A.biUnion fun S => (F d).tuples (points S) k

theorem card_basisUnion (A : Finset (Submodule K V)) {d k : ℕ} (kd : k≤d)
    (uniform : ∀ S∈A, finrank K S=k) :
    (basisUnion A d k).card=A.card*basisCount (Fintype.card K) k := by
  have dis : (A : Set (Submodule K V)).PairwiseDisjoint (fun S => (F d).tuples (points S) k) := by
    intro S hs T ht ne
    exact disjoint_left.mpr (fun _ a b => ne ((span_eq_of_tuple (uniform _ hs) a).symm.trans
      (span_eq_of_tuple (uniform _ ht) b)))
  rw [basisUnion,card_biUnion dis]
  calc
    _ = ∑ _∈A, basisCount (Fintype.card K) k := by
      apply sum_congr rfl
      intro S hs
      rw [(F d).card_tuples (compatible S d) kd,card_points,uniform _ hs]
      apply prod_congr rfl
      intro i _
      have a := pow_pos (Fintype.card_pos (α:=K)) k
      have b := pow_pos (Fintype.card_pos (α:=K)) i
      omega
    _ = _ := by simp

theorem family_eq (A : Finset (Submodule K V)) (d : ℕ) :
    (F d).family (blocks A) = basisUnion A d d := by
  ext w
  simp [Forbidding.family,blocks,basisUnion]

end
end KKEntropy.LinearSystem
