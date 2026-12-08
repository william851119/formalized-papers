import BrownErdosSos.PackingConflicts

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section

/-- The single-edge seed used for the partial Steiner system in (3). -/
def oneEdge (r t : ℕ) : Seed (Fin r) r t where
  E := {univ}
  J := univ.powersetCard t
  nonemptyE := singleton_nonempty _
  spanning := by simp [vertices]
  uniformE := by intro e h; obtain rfl := mem_singleton.mp h; simp
  uniformJ := fun _ h=>(mem_powersetCard.mp h).2
  reserved := by simp [shadow]

theorem oneEdge_ratio (r t : ℕ) : (oneEdge r t).ratio = 1/(r.choose t : ℝ) := by
  simp [oneEdge,Seed.ratio]

theorem oneEdge_girth (r t b : ℕ) : GirthAbove (oneEdge r t) b := by
  intro p size miss
  exact (miss (mem_powersetCard.mpr ⟨subset_univ _,size⟩)).elim

theorem oneEdge_strict (r t k : ℕ) (hk : 2≤k) : StrictFree (oneEdge r t).E (r-t) t k := by
  have free (s j : ℕ) (large : 2≤j) : Free (oneEdge r t).E s j := by
    intro A sub count
    have le : A.card≤1 := (card_le_card sub).trans_eq (card_singleton _)
    omega
  exact ⟨free _ _ hk,fun l low _=>free _ l low⟩

/-- For a one-edge seed a tight configuration of two or more edges would have to
use at least two copies. Thus the packed graph has the stronger all-length girth. -/
theorem oneEdge_high_girth {r t k n : ℕ} {M : Finset (Fin r ↪ Fin n)} (match' : Matches (oneEdge r t) M)
    (clean : ∀ Q⊆M,¬minimalConflict (oneEdge r t) k Q) :
    ∀ l,2≤l → l≤k → Free (combined (oneEdge r t).E M) ((r-t)*l+t) l := by
  intro l low high A sub cnt
  by_contra! small
  obtain ⟨f,_,within⟩ := one_copy_of_tight match' clean sub (cnt ▸ low) (cnt ▸ high)
    ⟨card_pos.mp (by omega),cnt ▸ small⟩
  have ub : A.card≤1 := (card_le_card within).trans_eq ((card_relabel ..).trans (card_singleton _))
  omega

end
end BrownErdosSos.Packing
