import KKEntropy.Forbidding
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness

namespace KKEntropy.LinearSystem
open Finset Submodule Module
open scoped Classical
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

abbrev Nonzero (V : Type*) [Zero V] := {v : V // v ≠ 0}

def generated (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (A : Multiset (Nonzero V)) : Submodule K V :=
  span K {v | ∃ x∈A, x.val=v}

omit [FiniteDimensional K V] in
@[simp] theorem generated_zero : generated K (0 : Multiset (Nonzero V))=⊥ := by
  simp [generated]
omit [FiniteDimensional K V] in
theorem generated_cons (A : Multiset (Nonzero V)) (x : Nonzero V) :
    generated K (x ::ₘ A)= generated K A ⊔ span K {x.val} := by
  unfold generated
  rw [sup_comm,← span_insert]
  congr 1
  ext v
  simp [eq_comm,or_and_right,exists_or]
theorem rank_cons (A : Multiset (Nonzero V)) (x : Nonzero V) :
    finrank K (generated K (x ::ₘ A))=
      if x.val∈generated K A then finrank K (generated K A) else finrank K (generated K A)+1 := by
  rw [generated_cons]
  split
  next h => rw [sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr h))]
  next h => exact Submodule.finrank_sup_span_singleton h

theorem rank_le (A : Multiset (Nonzero V)) : finrank K (generated K A)≤A.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x A ih => rw [rank_cons,Multiset.card_cons]; split <;> omega

omit [FiniteDimensional K V] in
theorem generated_le {A : Multiset (Nonzero V)} {S : Submodule K V} :
    generated K A≤S ↔ ∀ x∈A, x.val∈S := by
  unfold generated
  rw [span_le]
  constructor
  · exact fun h x hx => h ⟨x,hx,rfl⟩
  · rintro h v ⟨x,hx,rfl⟩
    exact h x hx

variable [Fintype K] [Fintype V]
def points (S : Submodule K V) : Finset (Nonzero V) := univ.filter fun x => x.val∈S

omit [FiniteDimensional K V] [Fintype K] in
@[simp] theorem mem_points {x : Nonzero V} {S : Submodule K V} : x∈points S ↔ x.val∈S := by
  simp [points]

omit [FiniteDimensional K V] in
theorem card_points (S : Submodule K V) : (points S).card=(Fintype.card K)^(finrank K S)-1 := by
  classical
  let T := (S : Set V).toFinset
  let e : Nonzero V ↪ V := Function.Embedding.subtype _
  have eq : (points S).map e=T.erase 0 := by
    ext v
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact mem_erase.mpr ⟨x.property,Set.mem_toFinset.mpr (mem_points.mp hx)⟩
    · intro h
      obtain ⟨ne,h⟩ := mem_erase.mp h
      exact mem_map.mpr ⟨⟨v,ne⟩,mem_points.mpr (Set.mem_toFinset.mp h),rfl⟩
  have h0 : (0:V)∈T := Set.mem_toFinset.mpr S.zero_mem
  calc
    _ = ((points S).map e).card := (card_map ..).symm
    _ = T.card-1 := by rw [eq,card_erase_of_mem h0]
    _ = _ := by rw [show T.card=Fintype.card S from Set.toFinset_card (S:Set V),Module.card_eq_pow_finrank (K:=K) (V:=S)]

/-- The linear-dependence example after Theorem 4.4. The good multisets
are independent vector families, recorded by equality of rank and length. -/
def system (d : ℕ) : Forbidding (Nonzero V) d (fun i => (Fintype.card K)^i-1) where
  good A := finrank K (generated K A)=A.card
  bad A := points (generated K A)
  zero_good := by simp
  c_zero := by simp
  c_mono hi _ := Nat.sub_le_sub_right (Nat.pow_le_pow_right Fintype.card_pos hi) _
  hereditary {A} {x} _ h := by
    rw [rank_cons,Multiset.card_cons] at h
    have := rank_le (K:=K) A
    split at h <;> omega
  mem_bad {A} {x} _ good := by
    rw [mem_points,rank_cons,Multiset.card_cons]
    split <;> simp_all
  card_bad _ good := by rw [card_points,good]

theorem compatible (S : Submodule K V) (d : ℕ) :
    (system (V:=V) (K:=K) d).Compatible (points S) := by
  intro A _ _ members x bad
  exact mem_points.mpr (generated_le.mpr (fun y hy => mem_points.mp (members y hy)) (mem_points.mp bad))

end
end KKEntropy.LinearSystem
