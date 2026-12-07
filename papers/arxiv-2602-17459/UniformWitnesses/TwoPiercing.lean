import UniformWitnesses.TwoCenters

namespace UniformWitnesses.Construction
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Both one-center classes occur exactly when the distinguished tail allows
the high intersection and its complement allows the low intersection. -/
theorem two_avoids_point (z w : V) (zw : z≠w) (Z : Finset V) {d s : ℕ}
    (sub : Z⊆univ\({z,w}:Finset V)) (hi : s≤Z.card)
    (low : d-s+1≤((univ\({z,w}:Finset V))\Z).card)
    (space : d≤(univ\({z,w}:Finset V)).card) (sp : 0<s) (hs : s≤d) (v : V) :
    ∃ X∈twoFamily z w Z d s, v∉X := by
  let K : Finset V := {z,w}
  let U : Finset V := univ\K
  have sides {A : Finset V} (a : A⊆U) :
      z∉A ∧ w∉A := by
    constructor
    · exact fun h => (mem_sdiff.mp (a h)).2 (by simp [K])
    · exact fun h => (mem_sdiff.mp (a h)).2 (by simp [K])
  have tail {A : Finset V} (a : A⊆U) {j : V} (hj : j∈K) :
      insert j A \ K=A := by
    ext i
    constructor
    · intro h
      rcases mem_insert.mp (mem_sdiff.mp h).1 with rfl|hA
      · exact False.elim ((mem_sdiff.mp h).2 hj)
      · exact hA
    · intro h
      exact mem_sdiff.mpr ⟨mem_insert_of_mem h,(mem_sdiff.mp (a h)).2⟩
  by_cases vz : v=z
  · subst v
    obtain ⟨D,hD,dc⟩ := exists_subset_card_eq low
    obtain ⟨A,da,au,ac⟩ := exists_subsuperset_card_eq (hD.trans sdiff_subset)
      (show D.card≤d by omega) space
    have cut : D⊆A\Z := fun i h => mem_sdiff.mpr ⟨da h,(mem_sdiff.mp (hD h)).2⟩
    have weak : ¬s≤(A∩Z).card := by
      have := card_le_card cut
      have := card_sdiff_add_card_inter A Z
      omega
    refine ⟨insert w A,mem_family.mpr ⟨by rw [card_insert_of_notMem (sides au).2,ac],
      ?_⟩,by simp [zw,(sides au).1]⟩
    rw [show insert w A \ ({z,w}:Finset V)=A from tail au (by simp [K])]
    simp [twoOwner,weak]
  by_cases vw : v=w
  · subst v
    obtain ⟨D,hD,dc⟩ := exists_subset_card_eq hi
    obtain ⟨A,da,au,ac⟩ := exists_subsuperset_card_eq (hD.trans sub) (show D.card≤d by omega) space
    have high : s≤(A∩Z).card := dc ▸ card_le_card (subset_inter da hD)
    refine ⟨insert z A,mem_family.mpr ⟨by rw [card_insert_of_notMem (sides au).1,ac],
      ?_⟩,by simp [zw.symm,(sides au).2]⟩
    rw [show insert z A \ ({z,w}:Finset V)=A from tail au (by simp [K])]
    simp [twoOwner,high]
  have vu : v∈U := by simp [U,K,vz,vw]
  obtain ⟨A,au,ac⟩ := exists_subset_card_eq (show d-1≤(U.erase v).card by
    rw [card_erase_of_mem vu]; change d≤U.card at space; omega)
  have aU := au.trans (erase_subset _ _)
  have av : v∉A := fun h => (mem_erase.mp (au h)).1 rfl
  let X := insert z (insert w A)
  refine ⟨X,mem_family.mpr ⟨?_,?_⟩,by simp [X,vz,vw,av]⟩
  · dsimp [X]
    rw [card_insert_of_notMem (by simp [zw,(sides aU).1]),card_insert_of_notMem (sides aU).2,ac]
    omega
  · have h := two_owner_mem z w Z s (X\K)
    exact (show ({z,w}:Finset V)⊆X by simp [X]) h

theorem two_piercing (z w : V) (zw : z≠w) (Z : Finset V) {d s : ℕ}
    (sub : Z⊆univ\({z,w}:Finset V)) (hi : s≤Z.card)
    (low : d-s+1≤((univ\({z,w}:Finset V))\Z).card)
    (space : d≤(univ\({z,w}:Finset V)).card) (sp : 0<s) (hs : s≤d) :
    Piercing (twoFamily z w Z d s) 2 := by
  refine ⟨⟨{z,w},by simp [zw],fun _ h => centers_hit (two_owner_mem z w Z s) h⟩,?_⟩
  intro T ht
  by_contra! small
  have cover : ∃ v, T⊆{v} := by
    by_cases h : T.Nonempty
    · obtain ⟨v,hv⟩ := h
      have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by simp; omega)
      exact ⟨v,eq.ge⟩
    · exact ⟨z,by simp [not_nonempty_iff_eq_empty.mp h]⟩
  obtain ⟨v,subT⟩ := cover
  obtain ⟨X,hX,hv⟩ := two_avoids_point z w zw Z sub hi low space sp hs v
  obtain ⟨a,ha⟩ := ht X hX
  exact hv (mem_singleton.mp (subT (mem_inter.mp ha).2) ▸ (mem_inter.mp ha).1)

end
end UniformWitnesses.Construction
