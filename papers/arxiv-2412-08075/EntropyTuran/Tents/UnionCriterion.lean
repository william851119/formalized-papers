import EntropyTuran.Tents.CutComparison
import EntropyTuran.Extremal.Main
import Mathlib.Order.Preorder.Finite

namespace EntropyTuran.Tents
open CliquePowers EntropyTuran.Extremal Finset
open scoped Classical
noncomputable section
variable {U : Type*} [DecidableEq U]

/-- Maximal members generate the same partial graph as the original finite
collection. Only these maximal faces receive fresh vertices in Section 6. -/
def maximalFaces (M : Finset (Finset U)) :=
  M.filter (fun E => Maximal (· ∈ M) E)

omit [DecidableEq U] in
theorem generated_maximal (M : Finset (Finset U)) (E : Finset U) :
    generated (maximalFaces M) E ↔ generated M E := by
  constructor
  · rintro ⟨D,mem,sub⟩
    exact ⟨D,(mem_filter.mp mem).1,sub⟩
  · rintro ⟨D,mem,sub⟩
    obtain ⟨B,inc,maximal⟩ := M.exists_le_maximal mem
    exact ⟨B,mem_filter.mpr ⟨maximal.1,maximal⟩,sub.trans inc⟩

def unionBags (c : ℕ) {i N : ℕ} (H : Finset (Cutoffs i N)) : Finset (Finset (CutVertex c N)) :=
  H.biUnion (fun T => univ.image (cutBag T.val))

def unionExtension (c k : ℕ) {i N : ℕ} (H : Finset (Cutoffs i N)) :=
  extension (maximalFaces (unionBags c H)) k

theorem union_sizes {c i N : ℕ} (H : Finset (Cutoffs i N)) :
    ∀ E ∈ maximalFaces (unionBags c H), E.card ≤ c+i+1 := by
  intro E mem
  obtain ⟨T,_,h⟩ := mem_biUnion.mp (mem_filter.mp mem).1
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  exact (cutForest T.val T.prop.1 T.prop.2).size ((cutForest T.val T.prop.1 T.prop.2).bag_face v)

/-- The combinatorial hypothesis of Theorem 8.1, on the actual extensions
of unions of the specified number of distinct cutoff forests. -/
def UnionCondition (F : Family) (k r : ℕ) : Prop :=
  ∀ (N t : ℕ), 0 < N → 0 < t → t < k → ∀ H : Finset (Cutoffs t N),
    H.card = (r-k+t).choose t + 1 → ¬HomFree F (unionExtension (k-1-t) k H)

variable {V : Type*} [DecidableEq V] {k r : ℕ} {G : Finset (Finset V)}

theorem union_cap (F : Family) (cond : UnionCondition F k r) (uni : Uniform G k) (free : HomFree F G)
    (t : ℕ) (tp : 0 < t) (lt : t < k) : CutMultiplicity G (k-1-t) t ((r-k+t).choose t) := by
  intro N z
  let c := k-1-t
  let s := univ.filter (fun T : Cutoffs t N => PartialHom (cutForest T.val T.prop.1 T.prop.2).face G z)
  let a := (r-k+t).choose t
  change s.card ≤ a
  by_contra! more
  obtain ⟨H,sub,card⟩ := exists_subset_card_eq (Nat.succ_le_of_lt more)
  have nonempty := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨T,hT⟩ := nonempty
  obtain ⟨m,_,_⟩ := T.prop.1
  have np : 0 < N := Nat.zero_lt_of_lt m.isLt
  have eq : c+t+1 = k := by dsimp [c]; omega
  have okay : PartialHom (generated (maximalFaces (unionBags c H))) G z := by
    intro E h
    obtain ⟨B,member,inside⟩ := (generated_maximal _ _).mp h
    obtain ⟨b,hb,look⟩ := mem_biUnion.mp member
    obtain ⟨v,_,vb⟩ := mem_image.mp look
    have live := (mem_filter.mp (sub hb)).2
    exact live E (Or.inr ⟨v,vb.symm ▸ inside⟩)
  have bounds (E) (h : E ∈ maximalFaces (unionBags c H)) : E.card ≤ k := (union_sizes H E h).trans_eq eq
  obtain ⟨f,_,maps⟩ := (proposition6_2 (U:=CutVertex c N) bounds uni z).mp okay
  apply cond N t np tp lt H card
  intro n B forb hom
  obtain ⟨g,images⟩ := hom
  apply free n B forb
  exact ⟨f ∘ g, fun E mem => by simpa only [image_image] using maps _ (images _ mem)⟩

end
end EntropyTuran.Tents
