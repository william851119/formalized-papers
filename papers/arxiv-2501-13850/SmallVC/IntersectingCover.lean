import SmallVC.Basic
import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace SmallVC
open Finset
variable {α : Type*} [DecidableEq α]

def MeetsAll (H : Finset (Finset α)) (U : Finset α) : Prop := ∀ A∈H, ∃ x∈A, x∈U

theorem count_extensions {n d : ℕ} {H : Finset (Finset (Fin n))} (uniform : Uniform H d)
    (U : Finset (Fin n)) (r : ℕ) (hr : U.card=r) (rd : r≤d) :
    (H.filter (U ⊆ ·)).card ≤ (n-r).choose (d-r) := by
  have sub : H.filter (U ⊆ ·) ⊆ ((univ : Finset (Fin n)).powersetCard d).filter (U ⊆ ·) := by
    intro A hA
    obtain ⟨a,u⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,uniform A a⟩,u⟩
  simpa [card_filter_powersetCard_subset _ _ d (subset_univ _) (hr ▸ rd),hr] using card_le_card sub

/-- In an intersecting family with no transversal smaller than r, branch
on a member disjoint from the currently chosen vertices until r are chosen. -/
theorem extension_cover_bound {n d r : ℕ} {H : Finset (Finset (Fin n))} (uniform : Uniform H d)
    (meet : (H : Set (Finset (Fin n))).Intersecting) (rd : r ≤ d)
    (noCover : ∀ U : Finset (Fin n), U.card<r → ¬MeetsAll H U) (k : ℕ)
    (U : Finset (Fin n)) (depth : U.card+k=r) :
    (H.filter (U ⊆ ·)).card ≤ d^k * (n-r).choose (d-r) := by
  classical
  induction k generalizing U with
  | zero =>
    simpa using count_extensions uniform U r (by omega) rd
  | succ k ih =>
    have fail := noCover U (by omega)
    simp only [MeetsAll,not_forall,not_exists,not_and] at fail
    obtain ⟨A,ha,away⟩ := fail
    let members (x : Fin n) := H.filter (insert x U ⊆ ·)
    have sub : H.filter (U ⊆ ·) ⊆ A.biUnion members := by
      intro X h
      obtain ⟨xf,ux⟩ := mem_filter.mp h
      obtain ⟨x,xa,xx⟩ := Finset.not_disjoint_iff.mp (meet ha xf)
      exact mem_biUnion.mpr ⟨x,xa,mem_filter.mpr ⟨xf,insert_subset xx ux⟩⟩
    calc _ ≤ _ := card_le_card sub
         _ ≤ ∑ x∈A, (members x).card := card_biUnion_le
         _ ≤ ∑ _∈A, d^k * (n-r).choose (d-r) := by
           apply sum_le_sum
           intro x hx
           apply ih
           rw [card_insert_of_notMem (away x hx)]
           omega
         _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,uniform A ha,pow_succ]; ring

theorem no_singleton_cover {n : ℕ} {H : Finset (Finset (Fin n))} (hn : H.Nonempty)
    (no : ¬ ∃ x, ∀ A∈H, x∈A) {U : Finset (Fin n)} (size : U.card<2) : ¬MeetsAll H U := by
  intro hits
  obtain ⟨A,ha⟩ := hn
  obtain ⟨x,_,xu⟩ := hits A ha
  have one : U.card=1 := by have := card_pos.mpr ⟨x,xu⟩; omega
  obtain ⟨a,rfl⟩ := card_eq_one.mp one
  apply no
  refine ⟨a,fun D hD => ?_⟩
  obtain ⟨y,yd,eq⟩ := hits D hD
  exact mem_singleton.mp eq ▸ yd

theorem two_cover_bound {n d : ℕ} {H : Finset (Finset (Fin n))} (hd : 2 ≤ d)
    (uniform : Uniform H d) (meet : (H : Set (Finset (Fin n))).Intersecting) (hn : H.Nonempty)
    (no : ¬ ∃ x, ∀ A∈H, x∈A) {U : Finset (Fin n)} (two : U.card=2) (hits : MeetsAll H U) :
    H.card ≤ 2*d*(n-2).choose (d-2) := by
  classical
  let T (x : Fin n) := H.filter ({x} ⊆ ·)
  have cover : H ⊆ U.biUnion T := by
    intro A ha
    obtain ⟨x,xa,xu⟩ := hits A ha
    exact mem_biUnion.mpr ⟨x,xu,mem_filter.mpr ⟨ha,singleton_subset_iff.mpr xa⟩⟩
  calc _ ≤ _ := card_le_card cover
       _ ≤ ∑ x∈U,(T x).card := card_biUnion_le
       _ ≤ ∑ _∈U, d*(n-2).choose (d-2) := by
         apply sum_le_sum
         intro x _
         simpa only [pow_one] using extension_cover_bound uniform meet hd
           (fun _ s => no_singleton_cover hn no s) 1 {x} (by simp)
       _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,two]; ring

end SmallVC
