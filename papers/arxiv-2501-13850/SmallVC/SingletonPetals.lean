import SmallVC.SingletonCenter

namespace SmallVC
open Finset

/-- In Lemma 5.3 at most d chosen petals occupy at most d(d−1)
vertices. Some further member avoids every one of those vertices. -/
private theorem extend_petals {n d : ℕ} {H P : Finset (Finset (Fin n))} {c : Fin n}
    (hd : 2≤d) (hn : 2*d≤n) (uniform : Uniform H d) (center : ∀ A∈H, c∈A)
    (large : 6*n^(d-2) ≤ H.card) (sub : P⊆H) (few : P.card ≤ d) :
    ∃ A∈H, A∉P ∧ ∀ B∈P, Disjoint (A.erase c) (B.erase c) := by
  classical
  let U := P.biUnion (fun B => B.erase c)
  have size : U.card ≤ d*(d-1) := by
    calc _ ≤ ∑ B∈P,(B.erase c).card := card_biUnion_le
         _ = ∑ _∈P,(d-1) := sum_congr rfl (fun B b => by rw [card_erase_of_mem (center B (sub b)),uniform B (sub b)])
         _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (d-1) few
  have different {x} (hx : x∈U) : x≠c := by
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_erase.mp h).1
  let T (x : Fin n) := H.filter ({c,x} ⊆ ·)
  let bad := U.biUnion T
  have bound : bad.card ≤ d*(d-1)*(n-2).choose (d-2) := by
    calc _ ≤ ∑ x∈U,(T x).card := card_biUnion_le
         _ ≤ ∑ _∈U,(n-2).choose (d-2) := by
           apply sum_le_sum
           intro x hx
           exact count_extensions uniform {c,x} 2 (by simp [(different hx).symm]) hd
         _ ≤ _ := by
           rw [sum_const,Nat.nsmul_eq_mul]
           exact Nat.mul_le_mul_right _ size
  obtain ⟨A,ha,out⟩ := exists_mem_notMem_of_card_lt_card ((bound.trans_lt (petal_room hd hn)).trans_le large)
  have separate (B) (b : B∈P) : Disjoint (A.erase c) (B.erase c) := by
    apply disjoint_left.mpr
    intro x xa xb
    apply out
    exact mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨B,b,xb⟩,
      mem_filter.mpr ⟨ha,insert_subset (center A ha) (singleton_subset_iff.mpr (mem_erase.mp xa).2)⟩⟩
  refine ⟨A,ha,?_,separate⟩
  intro a
  have empty := disjoint_self.mp (separate A a)
  have cnt := card_erase_add_one (center A ha)
  change A.erase c = ∅ at empty
  rw [empty,card_empty,uniform A ha] at cnt
  omega

/-- Lemma 5.3. The entire intersecting family contains one common center,
and d+1 distinct members have pairwise disjoint petals after erasing it. -/
theorem lemma5_3 {n d : ℕ} {H : Finset (Finset (Fin n))}
    (hd : 2≤d) (hn : 2*d≤n) (uniform : Uniform H d) (meet : (H : Set (Finset (Fin n))).Intersecting)
    (large : 6*n^(d-2) ≤ H.card) :
    ∃ c : Fin n, (∀ A∈H, c∈A) ∧ ∃ P⊆H, P.card=d+1 ∧
      (P : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase c) := by
  classical
  obtain ⟨c,center⟩ := common_of_large_intersecting hd hn uniform meet large
  refine ⟨c,center,?_⟩
  have build (k : ℕ) (cap : k≤d+1) : ∃ P⊆H, P.card=k ∧
      (P : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase c) := by
    induction k with
    | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
    | succ k ih =>
      obtain ⟨P,sub,size,apart⟩ := ih (by omega)
      obtain ⟨A,ha,fresh,sep⟩ := extend_petals hd hn uniform center large sub (by omega)
      refine ⟨insert A P,insert_subset ha sub,by rw [card_insert_of_notMem fresh,size],?_⟩
      intro X hx Y hy ne
      rcases mem_insert.mp hx with rfl|x
      · exact sep Y ((mem_insert.mp hy).resolve_left ne.symm)
      rcases mem_insert.mp hy with rfl|y
      · exact (sep X x).symm
      · exact apart x y ne
  exact build (d+1) le_rfl

end SmallVC
