import UniformWitnesses.TwoPiercing

namespace UniformWitnesses
open Finset Construction
open scoped Classical
noncomputable section

/-- Section 3.1 for every tail segment of the indicated size. Relabeling the two
centers and the segment recovers the intervals in the paper. -/
theorem section3_1 {d s n m : ℕ} (half : d<2*s) (sm : s<d)
    (room : d+3≤n) (ml : s+2≤m) (mr : m+d+1≤n+s) :
    ∃ (z w : Fin n) (Z : Finset (Fin n)), z≠w ∧ Z.card=m-2 ∧
      Z⊆univ\({z,w}:Finset (Fin n)) ∧
      let F := twoFamily z w Z d s
      Uniform F (d+1) ∧ UniformWitness F s ∧ F.card=(n-1).choose d ∧ Piercing F 2 ∧
        ∀ x, F≠star x d := by
  let z : Fin n := ⟨0,by omega⟩
  let w : Fin n := ⟨1,by omega⟩
  have zw : z≠w := by simp [z,w]
  let U := univ\({z,w}:Finset (Fin n))
  have uc : U.card=n-2 := by
    rw [show U=univ\({z,w}:Finset (Fin n)) from rfl,card_sdiff_of_subset (subset_univ _)]
    simp [zw]
  obtain ⟨Z,zu,zc⟩ := exists_subset_card_eq (show m-2≤U.card by omega)
  have hi : s≤Z.card := by omega
  have lo : d-s+1≤(U\Z).card := by rw [card_sdiff_of_subset zu,uc,zc]; omega
  have enough : d≤U.card := by omega
  have sp : 0<s := by omega
  have pierce := two_piercing z w zw Z zu hi lo enough sp sm.le
  refine ⟨z,w,Z,zw,zc,zu,family_uniform _ _ _,two_witness z w zw Z half sm,?_,pierce,?_⟩
  · simpa only [twoFamily,Fintype.card_fin] using
      family_card (twoOwner z w Z s) z (by simp) (two_owner_mem z w Z s) d
  · intro x eq
    obtain ⟨X,hX,abs⟩ := two_avoids_point z w zw Z zu hi lo enough sp sm.le x
    exact abs (mem_filter.mp (eq ▸ hX : X∈star x d)).2

/-- Theorem 1.5 with its corrected lower endpoint. -/
theorem theorem1_5 {d s n : ℕ} (half : d<2*s) (sm : s<d) (room : d+3≤n) :
    ∃ F : Finset (Finset (Fin n)), Uniform F (d+1) ∧ UniformWitness F s ∧
      F.card=(n-1).choose d ∧ Piercing F 2 ∧ ∀ x, F≠star x d := by
  obtain ⟨z,w,Z,_,_,_,h⟩ := section3_1 (m:=s+2) half sm room le_rfl (by omega)
  exact ⟨_,h⟩

end
end UniformWitnesses
