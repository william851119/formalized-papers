import SmallVC.Basic

namespace SmallVC
open Finset

variable {α : Type*} [DecidableEq α]

/-- The first five subfamilies in Section 3.4 are indexed by the
intersection with J and the location of the chosen missing witness. -/
def partOne (F : Finset (Finset α)) (w : Finset α → Finset α) (J : Finset α) (d : ℕ) :=
  F.filter fun A => Disjoint A J ∧ Disjoint (w A) J ∧ (w A).card = d-1

def partTwo (F : Finset (Finset α)) (w : Finset α → Finset α) (J : Finset α) (d : ℕ) :=
  F.filter fun A => Disjoint (w A) J ∧ (w A).card = d

def partThree (F : Finset (Finset α)) (w : Finset α → Finset α) (J : Finset α) (d : ℕ) :=
  F.filter fun A => (A ∩ J).card = 1 ∧ Disjoint (w A) J ∧ (w A).card = d-1

def partFour (F : Finset (Finset α)) (w : Finset α → Finset α) (J : Finset α) (d : ℕ) :=
  F.filter fun A => (A ∩ J).card = 1 ∧ (w A ∩ J).card = 1 ∧ (w A \ J).card = d-1

def partFive (F : Finset (Finset α)) (w : Finset α → Finset α) (J : Finset α) (_d : ℕ) :=
  F.filter fun A => (A ∩ J).card = 2 ∧ A \ J ⊆ w A

def partSix (F : Finset (Finset α)) (w : Finset α → Finset α) (J : Finset α) (d : ℕ) :=
  F \ (partOne F w J d ∪ (partTwo F w J d ∪ partThree F w J d) ∪
    (partFour F w J d ∪ partFive F w J d))

/-- The d-uniform hypergraph outside J in (3). -/
def outsideEdges (F : Finset (Finset α)) (J : Finset α) :=
  (F.filter fun A => (A ∩ J).card = 1).image fun A => A \ J

theorem card_partition (F : Finset (Finset α)) (w : Finset α → Finset α) (J : Finset α) (d : ℕ) :
    F.card ≤ (partOne F w J d).card + (partTwo F w J d ∪ partThree F w J d).card +
      (partFour F w J d ∪ partFive F w J d).card + (partSix F w J d).card := by
  let U := partOne F w J d ∪ (partTwo F w J d ∪ partThree F w J d)
  let V := partFour F w J d ∪ partFive F w J d
  have bound := card_union_le (partOne F w J d) (partTwo F w J d ∪ partThree F w J d)
  have cover : F ⊆ U ∪ V ∪ partSix F w J d := by
    intro A h
    by_cases member : A ∈ U ∪ V
    · exact mem_union_left _ member
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,member⟩)
  exact (card_le_card cover).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add_right ((card_union_le U V).trans (Nat.add_le_add_right bound _)) _

end SmallVC
