import ConvexHoles.Perspective
import ConvexHoles.HoleCount
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace ConvexHoles
open Finset
noncomputable section
open scoped Classical

/-- In coordinates with the pivot at zero, the cone over a k-flat in the
height-one hyperplane lies in a linear subspace of dimension at most k+1. -/
private theorem cone_flat {d : ℕ} (s : AffineSubspace ℝ (Space d)) {a : Space d} (ha : a∈s) :
    ∃ M : Submodule ℝ (Space d × ℝ), Module.finrank ℝ M ≤ Module.finrank ℝ s.direction+1 ∧
      ∀ z : Space d × ℝ, z.2 ≠ 0 → perspective z ∈ s → z∈M := by
  let F := LinearMap.inl ℝ (Space d) ℝ
  let H := s.direction.map F
  let L := ℝ ∙ (a,(1:ℝ))
  let M := H ⊔ L
  have dimH := Submodule.finrank_map_le F s.direction
  have dimL : Module.finrank ℝ L ≤ 1 := by
    simpa [L] using (finrank_span_le_card (R:=ℝ) ({(a,(1:ℝ))} : Set (Space d × ℝ)))
  refine ⟨M,(Submodule.finrank_add_le_finrank_add_finrank H L).trans (Nat.add_le_add dimH dimL),?_⟩
  intro z nonzero mem
  have horiz : (perspective z-a,(0:ℝ)) ∈ H := ⟨_,AffineSubspace.vsub_mem_direction mem ha,rfl⟩
  have ray : (a,(1:ℝ)) ∈ L := Submodule.subset_span (Set.mem_singleton _)
  have unit : (perspective z,(1:ℝ)) ∈ M := by
    simpa using M.add_mem (Submodule.mem_sup_left horiz) (Submodule.mem_sup_right ray)
  have scale := M.smul_mem z.2 unit
  simpa [perspective,smul_smul,nonzero] using scale

/-- Count a positive-side subset whose projection lies on a proper flat. The
pivot consumes one of the permitted points on the lifted flat. -/
private theorem preimage_flat_count {d : ℕ} {p : Space (d+1)} {V I : Finset (Space (d+1))}
    (hp : p∈V) (gp : GeneralPosition V) (φ : Space (d+1) ≃ᵃ[ℝ] (Space d × ℝ)) (zero : φ p=0)
    (sub : I⊆positiveSide φ V) (s : AffineSubspace ℝ (Space d)) (dim : Module.finrank ℝ s.direction<d)
    (inside : ∀ x∈I, perspective (φ x)∈s) :
    I.card ≤ Module.finrank ℝ s.direction+1 := by
  by_cases nonempty : I.Nonempty
  · obtain ⟨x,hx⟩ := nonempty
    obtain ⟨M,rank,contains⟩ := cone_flat s (inside x hx)
    let W := M.toAffineSubspace.map φ.symm.toAffineMap
    have dimW : Module.finrank ℝ W.direction ≤ Module.finrank ℝ s.direction+1 := by
      dsimp only [W]
      rw [AffineSubspace.map_direction, Submodule.toAffineSubspace_direction]
      exact (Submodule.finrank_map_le _ _).trans rank
    have memW y (hy : φ y ∈ M) : y ∈ W := ⟨φ y,hy,φ.symm_apply_apply y⟩
    have incl : insert p I ⊆ V.filter (·∈W) := by
      apply insert_subset
      · exact mem_filter.mpr ⟨hp,memW p (zero ▸ M.zero_mem)⟩
      · intro y hy
        obtain ⟨hv,pos⟩ := mem_filter.mp (sub hy)
        exact mem_filter.mpr ⟨hv,memW y (contains _ pos.ne' (inside y hy))⟩
    have out : p∉I := by
      intro pin
      have h := (mem_filter.mp (sub pin)).2
      simp [zero] at h
    have bd := (card_le_card incl).trans (gp W (by omega))
    rw [card_insert_of_notMem out] at bd
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

theorem perspective_generalPosition {d : ℕ} {p : Space (d+1)} {V : Finset (Space (d+1))}
    (hp : p∈V) (gp : GeneralPosition V) (φ : Space (d+1) ≃ᵃ[ℝ] (Space d × ℝ)) (zero : φ p=0) :
    GeneralPosition ((positiveSide φ V).image (perspective ∘ φ)) := by
  intro s small
  let I := (positiveSide φ V).filter (fun y => perspective (φ y) ∈ s)
  have count := preimage_flat_count hp gp φ zero (filter_subset ..) s small
    (fun x (hx : x∈I) => (mem_filter.mp hx).2)
  rw [filter_image]
  exact (card_image_le).trans count

theorem perspective_injOn {d : ℕ} (hd : 0<d) {p : Space (d+1)} {V : Finset (Space (d+1))}
    (hp : p∈V) (gp : GeneralPosition V) (φ : Space (d+1) ≃ᵃ[ℝ] (Space d × ℝ)) (zero : φ p=0) :
    Set.InjOn (perspective ∘ φ) ((positiveSide φ V):Set (Space (d+1))) := by
  intro x hx y hy eq
  let a := perspective (φ x)
  let s := affineSpan ℝ ({a} : Set (Space d))
  have rk : Module.finrank ℝ s.direction=0 := by simp [s,direction_affineSpan,vectorSpan_singleton]
  have incl : ({x,y} : Finset _) ⊆ positiveSide φ V := insert_subset hx (singleton_subset_iff.mpr hy)
  have belongs : a∈s := subset_affineSpan ℝ _ (Set.mem_singleton _)
  have every z (hz : z∈({x,y} : Finset _)) : perspective (φ z)∈s := by
    rcases mem_insert.mp hz with rfl | h
    · exact belongs
    · rw [mem_singleton.mp h]
      change a=perspective (φ y) at eq
      rw [←eq]
      exact belongs
  have bd := preimage_flat_count hp gp φ zero incl s (rk ▸ hd) every
  by_contra neq
  simpa [rk,neq] using bd

end
end ConvexHoles
