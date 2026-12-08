import BoxDichotomy.SweepCover
import Mathlib.Data.Finset.Max

namespace BoxDichotomy.Sweep
open Finset
open scoped Classical
noncomputable section
variable {n T t : ℕ} {A : ℕ→Finset (Fin n)}

def ConvexRange (Q : Finset (Fin n)) := ∀ {u v w},u∈Q→w∈Q→u≤v→v≤w→v∈Q

def boundary (C : Cover A T t) (k : ℕ) (Q : Finset (Fin n)) :=
  (C.live k).filter fun l=>(C.region l ∩ Q).Nonempty ∧ (¬C.region l⊆Q ∨ l∉C.regular)

def full (C : Cover A T t) (k : ℕ) (Q : Finset (Fin n)) :=
  C.regular.filter fun l=>l∈C.live k ∧ C.region l⊆Q

private theorem region_owners (C : Cover A T t) {k : ℕ} (hk : k≤T) (v : Fin n) :
    ((C.live k).filter fun l=>v∈C.region l).card≤1 := by
  apply card_le_one.mpr
  intro l hl m hm
  by_contra ne
  obtain ⟨live,mem⟩ := mem_filter.mp hl
  obtain ⟨live',mem'⟩ := mem_filter.mp hm
  exact Finset.disjoint_left.mp (C.disjoint k hk l live m live' ne) mem mem'

/-- At most two partially hit regular blocks, one at each end of the query.
A small live block always comprises the entire partition. -/
theorem boundary_card (C : Cover A T t) {k : ℕ} (hk : k≤T) (Q : Finset (Fin n)) (conv : ConvexRange Q) :
    (boundary C k Q).card≤2 := by
  by_cases single : ∃l∈C.live k,l∉C.regular
  · obtain ⟨l,hl,small⟩ := single
    calc (boundary C k Q).card ≤ (C.live k).card := card_le_card (filter_subset ..)
         _ ≤ 2 := by rw [C.small_alone k hk l hl small,card_singleton]; decide
  by_cases ne : Q.Nonempty
  · let lo := Q.min' ne
    let hi := Q.max' ne
    let owns (v : Fin n) := (C.live k).filter fun l=>v∈C.region l
    have sub : boundary C k Q⊆owns lo∪owns hi := by
      intro l hl
      obtain ⟨live,⟨v,hv⟩,cut⟩ := mem_filter.mp hl
      obtain ⟨vl,vq⟩ := mem_inter.mp hv
      have outside := cut.resolve_right (fun x=>single ⟨l,live,x⟩)
      obtain ⟨w,wl,wq⟩ := not_subset.mp outside
      by_cases le : w≤lo
      · exact mem_union_left _ (mem_filter.mpr ⟨live,C.convex l wl vl le (min'_le _ _ vq)⟩)
      · have ge : hi≤w := by
          by_contra! bad
          exact wq (conv (min'_mem ..) (max'_mem ..) (le_of_not_ge le) bad.le)
        exact mem_union_right _ (mem_filter.mpr ⟨live,C.convex l vl wl (le_max' _ _ vq) ge⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add (region_owners C hk lo) (region_owners C hk hi)))
  · simp [boundary,not_nonempty_iff_eq_empty.mp ne]

/-- Count the incidence edges of one query using the touched blocks. -/
theorem query_count (C : Cover A T t) {k : ℕ} (hk : k≤T) (Q : Finset (Fin n)) (conv : ConvexRange Q) :
    ((A k)∩Q).card ≤ 10*t + (full C k Q).card*(5*t) := by
  let D := (boundary C k Q)∪(full C k Q)
  have sub : A k∩Q ⊆ D.biUnion (fun l=>C.region l∩A k) := by
    intro v hv
    obtain ⟨act,q⟩ := mem_inter.mp hv
    obtain ⟨l,live,mem⟩ := C.covers k hk v act
    refine mem_biUnion.mpr ⟨l,?_,mem_inter.mpr ⟨mem,act⟩⟩
    by_cases reg : l∈C.regular
    · by_cases yes : C.region l⊆Q
      · exact mem_union_right _ (mem_filter.mpr ⟨reg,live,yes⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨live,⟨v,mem_inter.mpr ⟨mem,q⟩⟩,Or.inl yes⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨live,⟨v,mem_inter.mpr ⟨mem,q⟩⟩,Or.inr reg⟩)
  calc _ ≤ ∑ l∈D,(C.region l∩A k).card := (card_le_card sub).trans card_biUnion_le
       _ ≤ ∑ _l∈D,5*t := sum_le_sum (fun l hl=>C.size k hk l
         ((mem_union.mp hl).elim (fun h=>(mem_filter.mp h).1) (fun h=>(mem_filter.mp h).2.1)))
       _ = D.card*(5*t) := by simp
       _ ≤ ((boundary C k Q).card+(full C k Q).card)*(5*t) :=
         Nat.mul_le_mul_right _ (card_union_le ..)
       _ ≤ _ := by
         rw [Nat.add_mul]
         apply Nat.add_le_add_right
         simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right (5*t) (boundary_card C hk Q conv)

end
end BoxDichotomy.Sweep
