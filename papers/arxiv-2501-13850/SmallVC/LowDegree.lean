import SmallVC.Partition
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace SmallVC
open Finset
variable {α : Type*} [DecidableEq α]

def lowDegree (V : Finset α) (E : Finset (Finset α)) (k t : ℕ) :=
  (V.powersetCard k).filter fun C => (E.filter (C ⊆ ·)).card ≤ t

/-- Count incidences between sparse k-faces and the missing (k+1)-edges.
Each missing edge can occur at most k+1 times. -/
theorem lowDegree_incidence (V : Finset α) (E : Finset (Finset α)) (k t : ℕ) :
    (lowDegree V E k t).card * (V.card-k-t) ≤ ((V.powersetCard (k+1)) \ E).card * (k+1) := by
  classical
  let M := V.powersetCard (k+1) \ E
  apply card_mul_le_card_mul (fun C D : Finset α => C ⊆ D)
  · intro C hC
    obtain ⟨inV, few⟩ := mem_filter.mp hC
    obtain ⟨sub,size⟩ := mem_powersetCard.mp inV
    have total : ((V.powersetCard (k+1)).filter (C ⊆ ·)).card = V.card-k := by
      rw [card_filter_powersetCard_subset _ _ _ sub (by omega),size]
      simp
    have cover : (V.powersetCard (k+1)).filter (C ⊆ ·) ⊆ M.filter (C ⊆ ·) ∪ E.filter (C ⊆ ·) := by
      intro D h
      obtain ⟨mem, contains⟩ := mem_filter.mp h
      by_cases e : D ∈ E
      · exact mem_union_right _ (mem_filter.mpr ⟨e,contains⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem,e⟩,contains⟩)
    have cap := (card_le_card cover).trans (card_union_le _ _)
    change _ ≤ (M.filter (C ⊆ ·)).card
    omega
  · intro D hD
    have size := (mem_powersetCard.mp (mem_sdiff.mp hD).1).2
    have sub : (lowDegree V E k t).filter (· ⊆ D) ⊆ D.powersetCard k := by
      intro C h
      obtain ⟨c,cd⟩ := mem_filter.mp h
      exact mem_powersetCard.mpr ⟨cd,(mem_powersetCard.mp (mem_filter.mp c).1).2⟩
    have cap := card_le_card sub
    rw [card_powersetCard, size, Nat.choose_symm_add] at cap
    simpa [Finset.bipartiteBelow] using cap

/-- Fact 3.6. Outside J, at most 4dK of the (d−1)-faces have degree
at most 100d+|J| when at most Kn of the possible d-edges are missing. -/
theorem fact3_6 {V : Finset α} {E : Finset (Finset α)} {n j d : ℕ} {K : ℝ}
    (hd : 0 < d) (large : 404*d ≤ n) (small : 4*j ≤ n) (size : V.card = n-j)
    (density : (((V.powersetCard d) \ E).card : ℝ) ≤ K*n) :
    ((lowDegree V E (d-1) (100*d+j)).card : ℝ) ≤ 4*d*K := by
  have step := lowDegree_incidence V E (d-1) (100*d+j)
  rw [Nat.sub_add_cancel hd] at step
  have room : n ≤ 4 * (V.card-(d-1)-(100*d+j)) := by omega
  have count := (Nat.mul_le_mul_left (lowDegree V E (d-1) (100*d+j)).card room)
  have natBound : (lowDegree V E (d-1) (100*d+j)).card*n ≤ 4*(((V.powersetCard d) \ E).card*d) := by
    calc _ ≤ _ := count
         _ = 4*((lowDegree V E (d-1) (100*d+j)).card*(V.card-(d-1)-(100*d+j))) := by ring
         _ ≤ _ := Nat.mul_le_mul_left 4 step
  have bound : ((lowDegree V E (d-1) (100*d+j)).card : ℝ)*n ≤
      4*((((V.powersetCard d) \ E).card : ℝ)*d) := by exact_mod_cast natBound
  have positive : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  apply le_of_mul_le_mul_right (a := (n:ℝ)) _ positive
  calc _ ≤ _ := bound
       _ ≤ 4*((K*n)*d) := by gcongr
       _ = _ := by ring

end SmallVC
