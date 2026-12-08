import VertexMinor.GraphExtension
import VertexMinor.RankEdge

namespace VertexMinor
open SimpleGraph Finset Rank Matrix
open scoped Classical
noncomputable section

def rankCount (n a : ℕ) := (rankClass (Fin n) a).card

theorem rankCount_zero (n : ℕ) : rankCount n 0=1 := by simp [rankCount,rankClass_zero]

theorem rankCount_one (n : ℕ) : rankCount n 1=0 := by
  rw [rankCount,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro G mem
  have h : graphRank G=1 := (mem_filter.mp mem).2
  have nz : G≠⊥ := fun eq => by have z := (rank_zero_iff G).mpr eq; omega
  have lo := two_le_graphRank G nz
  omega

theorem rankCount_too_large {n a : ℕ} (lt : n<a) : rankCount n a=0 := by
  rw [rankCount,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro G mem
  have h : graphRank G=a := (mem_filter.mp mem).2
  have bound : graphRank G≤n := by simpa only [graphRank,Fintype.card_fin] using
    (G.adjMatrix K).rank_le_card_width
  omega

private theorem rankCount_sum (n a : ℕ) :
    rankCount n a=∑ G : SimpleGraph (Fin n),if graphRank G=a then 1 else 0 := by
  simp [rankCount,rankClass,sum_boole]

private theorem extension_fibre (n a : ℕ) (G : SimpleGraph (Fin n)) :
    (∑ w : Fin n → K, if graphRank (extend G w)=a+2 then 1 else 0) =
      (if graphRank G=a+2 then 2^(a+2) else 0) +
      (if graphRank G=a then 2^n-2^a else 0) := by
  let S := (columnSpace G).carrier.toFinset
  have card : S.card=2^(graphRank G) := by simpa [S] using card_columnSpace G
  have outside : Sᶜ.card=2^n-2^(graphRank G) := by simp [card_compl,card,Fintype.card_pi,ZMod.card]
  let f (w : Fin n→K) := if graphRank (extend G w)=a+2 then 1 else 0
  change (∑ w,f w)=_
  rw [←sum_add_sum_compl S f]
  have first : (∑ w∈S,f w)=(if graphRank G=a+2 then S.card else 0) := by
    trans ∑ _w∈S,(if graphRank G=a+2 then 1 else 0)
    · apply sum_congr rfl
      intro w hw
      simp only [f,extend_rank,if_pos (show w∈columnSpace G by simpa [S] using hw),add_zero]
    · by_cases h : graphRank G=a+2 <;> simp [h]
  have second : (∑ w∈Sᶜ,f w)=(if graphRank G=a then Sᶜ.card else 0) := by
    trans ∑ _w∈Sᶜ,(if graphRank G=a then 1 else 0)
    · apply sum_congr rfl
      intro w hw
      have out : w∉columnSpace G := by simpa [S] using hw
      simp only [f,extend_rank,if_neg out,Nat.add_right_cancel_iff]
    · by_cases h : graphRank G=a <;> simp [h]
  rw [first,second,card,outside]
  split_ifs <;> simp_all

/-- In a one-vertex extension, precisely 2ᵗ neighbour vectors preserve rank
t. Every other vector raises the rank by two. -/
theorem rankCount_succ (n a : ℕ) : rankCount (n+1) (a+2) =
    2^(a+2)*rankCount n (a+2) + (2^n-2^a)*rankCount n a := by
  rw [rankCount_sum,←(extendEquiv n).sum_comp]
  simp only [Fintype.sum_prod_type]
  change (∑ G : SimpleGraph (Fin n),∑ w : Fin n→K,
    if graphRank (extend G w)=a+2 then 1 else 0)=_
  simp_rw [extension_fibre]
  rw [sum_add_distrib,rankCount_sum,rankCount_sum,mul_sum,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro G _ <;> split_ifs <;> simp

end
end VertexMinor
