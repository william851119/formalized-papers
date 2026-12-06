import Spread.GenericExtension
import Spread.GeometryBound
import Spread.WeakNikodym

namespace Spread
open Finset
open scoped Classical
noncomputable section
universe u v
variable {F : Type u} [Field F] [Fintype F] {E : Type v} [Field E] {s : ℕ}

/-- The punctured base-field lines supply the marked points in Theorem 4.1.
The further hyperplane section avoids every point over the first extension. -/
theorem spread_complement_bound (φ : F →+* E) (N : Finset (Fin (s+1) → F))
    (L : ↥Nᶜ → Line F (s+1)) (associated : Associated N L)
    (spread : LinesSpread (fun i ↦ (L i).extend φ)) :
    (Nᶜ.card:ℝ) ≤ (2*((s+1:ℕ):ℝ))*(Fintype.card F:ℝ)^(((s+1:ℕ):ℝ)-1/((s+1:ℕ):ℝ)) := by
  let ψ := genericEmbedding E s
  let ρ := ψ.comp φ
  obtain ⟨H,hH,avoid⟩ := exists_extended_avoiding (fun i ↦ (L i).extend φ) spread
  have sections : SpreadSection (fun i ↦ (L i).extend ρ) H := by
    simpa only [Line.extend_comp] using hH
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have bound := theorem_four_one hq H (fun i ↦ (L i).extend ρ) sections
    (puncturedLift ρ N L) (fun i _ hx ↦ puncturedLift_onLine L ρ i hx)
    (puncturedLift_card associated ρ) (by
      intro i x hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      exact avoid (φ ∘ y)) (puncturedLift_room associated ρ)
  simpa only [Fintype.card_coe] using bound

theorem theorem_one_two_explicit (φ : F →+* E) (N : Finset (Fin (s+1) → F))
    (L : ↥Nᶜ → Line F (s+1)) (associated : Associated N L)
    (spread : LinesSpread (fun i ↦ (L i).extend φ)) :
    (Fintype.card F:ℝ)^(s+1) - (2*((s+1:ℕ):ℝ))*
      (Fintype.card F:ℝ)^(((s+1:ℕ):ℝ)-1/((s+1:ℕ):ℝ)) ≤ (N.card:ℝ) := by
  have bound := spread_complement_bound φ N L associated spread
  have total := N.card_compl_add_card
  simp only [Fintype.card_fun,Fintype.card_fin] at total
  have realTotal : (Nᶜ.card:ℝ)+(N.card:ℝ)=(Fintype.card F:ℝ)^(s+1) := by exact_mod_cast total
  linarith

/-- Theorem 1.2. The constant depends only on the positive dimension.
The chosen associated lines certify the weak Nikodym condition. -/
theorem theorem_one_two (s : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (F : Type u) [Field F] [Fintype F] (E : Type v) [Field E] (φ : F →+* E)
      (N : Finset (Fin (s+1) → F)) (L : ↥Nᶜ → Line F (s+1)),
      Associated N L → LinesSpread (fun i ↦ (L i).extend φ) →
      (Fintype.card F:ℝ)^(s+1)-C*(Fintype.card F:ℝ)^(((s+1:ℕ):ℝ)-1/((s+1:ℕ):ℝ))≤(N.card:ℝ) := by
  refine ⟨2*((s+1:ℕ):ℝ),by positivity,?_⟩
  intro F _ _ E _ φ N L ha hs
  exact theorem_one_two_explicit φ N L ha hs

end
end Spread
