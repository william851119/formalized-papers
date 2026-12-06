import Spread.CartesianGrid
import Spread.MainTheorem

/-! The affine Cartesian hyperplane section in the example after Theorem 1.2. -/

namespace Spread
open Kakeya
open scoped Classical
noncomputable section
variable {F E ι κ : Type*} [Field F] [Field E] [Fintype ι] [Fintype κ] {s : ℕ}

theorem PointsSpread.affine_image {p : ι → Fin s → E} (h : PointsSpread p)
    (A : (Fin s → E) ≃ᵃ[E] (Fin s → E)) : PointsSpread (fun i => A (p i)) := by
  intro ε hε
  obtain ⟨n₀,h₀⟩ := h ε hε
  refine ⟨n₀,fun n hn f deg van => ?_⟩
  apply (affinePullback A).injective
  rw [map_zero]
  exact h₀ n hn _ (by simpa only [affinePullback_degree] using deg)
    (fun i => (affine_point_order A (p i) n f).mpr (van i))

theorem pointsSpread_of_same_range {p : ι → Fin s → E} {z : κ → Fin s → E}
    (hp : Function.Injective p) (hz : Function.Injective z) (range : Set.range p=Set.range z)
    (h : PointsSpread z) : PointsSpread p := by
  let e := (Equiv.ofInjective p hp).trans ((Equiv.setCongr range).trans (Equiv.ofInjective z hz).symm)
  have card := Fintype.card_congr e
  intro ε hε
  obtain ⟨n₀,h₀⟩ := h ε hε
  refine ⟨n₀,fun n hn f deg van => h₀ n hn f (by rwa [←card]) ?_⟩
  intro j
  have mem : z j ∈ Set.range p := range ▸ Set.mem_range_self j
  obtain ⟨i,hi⟩ := mem
  exact hi ▸ van i

/-- The chart of H identifies an arbitrary affine copy of a Cartesian product with
an invertible affine image of the coordinate grid. -/
theorem linesSpread_of_grid_section (H : Plane E s) (L : ι → Line E (s+1))
    (trans : ∀ i, H.transverse (L i)) (distinct : Function.Injective (fun i => H.sectionPoint (L i)))
    (A : Fin s → Finset E) {a : ℕ} (size : ∀ i, (A i).card=a)
    (φ : (Fin s → E) ≃ᵃ[E] (Fin s → E))
    (sectionPoints : Set.range (fun i => H.sectionPoint (L i)) =
      Set.range (fun x : GridPoints A => φ (fun j => (x j).val))) : LinesSpread L := by
  refine ⟨H,trans,distinct,pointsSpread_of_same_range distinct ?_ sectionPoints ?_⟩
  · intro x y h
    exact funext (fun j => Subtype.ext (congrFun (φ.injective h) j))
  · apply PointsSpread.affine_image _ φ
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · intro ε _
      refine ⟨0, fun n hn f _ van => ?_⟩
      let p : GridPoints A := fun j => Fin.elim0 j
      have zero := van p 0 (by simpa using hn)
      rw [Kakeya.eval_hasse] at zero
      rw [f.eq_C_of_isEmpty] at zero ⊢
      simpa [Kakeya.shift] using zero
    · exact cartesian_points_spread hs A size

theorem grid_section_bound [Fintype F] (ιFE : F →+* E) (N : Finset (Fin (s+1) → F))
    (L : ↥Nᶜ → Line F (s+1)) (associated : Associated N L) (H : Plane E s)
    (trans : ∀ i, H.transverse ((L i).extend ιFE))
    (distinct : Function.Injective (fun i => H.sectionPoint ((L i).extend ιFE)))
    (A : Fin s → Finset E) {a : ℕ} (size : ∀ i, (A i).card=a)
    (φ : (Fin s → E) ≃ᵃ[E] (Fin s → E))
    (sectionPoints : Set.range (fun i => H.sectionPoint ((L i).extend ιFE)) =
      Set.range (fun x : GridPoints A => φ (fun j => (x j).val))) :
    (Fintype.card F:ℝ)^(s+1)-(2*((s+1:ℕ):ℝ))*(Fintype.card F:ℝ)^
      (((s+1:ℕ):ℝ)-1/((s+1:ℕ):ℝ)) ≤ (N.card:ℝ) :=
  theorem_one_two_explicit ιFE N L associated
    (linesSpread_of_grid_section H _ trans distinct A size φ sectionPoints)

end
end Spread
