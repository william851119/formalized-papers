import KKEntropy.SetApplication
namespace KKEntropy.Distinct
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum a tuple statistic that vanishes on repetitions and is otherwise a function
of its underlying set. Each unordered k-set has precisely k! orderings. -/
theorem sum_orderings (k : ℕ) (h : (Fin k → V) → ℝ) (g : Finset V → ℝ)
    (distinct : ∀ w, (bag w).Nodup → h w=g (support w)) (repeated : ∀ w, ¬(bag w).Nodup → h w=0) :
    (∑ w,h w)=(k.factorial:ℝ)*∑ S∈(univ : Finset V).powersetCard k,g S := by
  classical
  let F := system V k
  let L := (univ : Finset V).powersetCard k
  have size : ∀ S∈L,S.card=k := fun _ hs => mem_powersetCard_univ.mp hs
  have mem {w : Fin k → V} (nd : (bag w).Nodup) : w∈F.family L := by
    have ord : w∈F.tuples (support w) k := F.mem_tuples.mpr ⟨fun i =>
      Multiset.mem_toFinset.mpr (mem_bag.mpr ⟨i,rfl⟩),nd⟩
    exact mem_biUnion.mpr ⟨_,mem_powersetCard_univ.mpr (tuple_support ord).2,ord⟩
  calc
    _ = ∑ w∈F.family L,h w := (sum_subset (subset_univ _) (fun w _ hw => repeated w (fun nd => hw (mem nd)))).symm
    _ = ∑ S∈L,∑ w∈F.tuples S k,h w := sum_biUnion (blocks_disjoint size)
    _ = ∑ S∈L,(k.factorial:ℝ)*g S := by
      apply sum_congr rfl
      intro S hs
      have card : (F.tuples S k).card=k.factorial := by
        rw [F.card_tuples (compatible k S) le_rfl,size _ hs]
        exact (Nat.descFactorial_eq_prod_range k k).symm.trans (Nat.descFactorial_self k)
      have val w (hw : w∈F.tuples S k) : h w=g S := by
        obtain ⟨sub,sz⟩ := tuple_support hw
        rw [distinct w (F.mem_tuples.mp hw).2,eq_of_subset_of_card_le sub (by rw [sz,size _ hs])]
      calc
        _ = ∑ _∈F.tuples S k,g S := sum_congr rfl val
        _ = _ := by simp [card]
    _ = _ := (mul_sum ..).symm

end
end KKEntropy.Distinct
