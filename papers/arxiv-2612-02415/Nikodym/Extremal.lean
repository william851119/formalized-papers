import Nikodym.Incidence
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The two incidence maxima and their relations to Nikodym sets in §1. -/

open Finset
open scoped Classical

namespace Nikodym

variable (K : Type*) [Field K] [Fintype K] (d : ℕ)

def IsProduct (P : Set (Point K d)) : Prop :=
  ∃ A : Fin d → Set K, P = Set.pi Set.univ A

/-- Maximize the number of distinct points in a matching, with geometric lines. -/
noncomputable def IM : ℕ :=
  (univ : Finset (Set (Point K d))).sup (fun P => if IsInducedMatching P then P.ncard else 0)

/-- The maximum is taken only over matchings whose point set is a Cartesian product. -/
noncomputable def productIM : ℕ :=
  (univ : Finset (Set (Point K d))).sup (fun P => if IsInducedMatching P ∧ IsProduct K d P then P.ncard else 0)

variable {K d}

theorem card_le_IM (P : Set (Point K d)) (matchP : IsInducedMatching P) :
    P.ncard ≤ IM K d := by
  classical
  simpa [IM, matchP] using
    (Finset.le_sup (s := (univ : Finset (Set (Point K d))))
      (f := fun S => if IsInducedMatching S then S.ncard else 0) (mem_univ P))

theorem weak_complement_le_IM (N : Set (Point K d)) (h : IsWeakNikodym N) :
    Nᶜ.ncard ≤ IM K d := card_le_IM Nᶜ ((weak_iff_compl_matching N).mp h)

/-- The maximum induced matching size is the deficit of the smallest weak Nikodym set. -/
theorem IM_attained_as_weak_complement :
    ∃ N : Set (Point K d), IsWeakNikodym N ∧ Nᶜ.ncard = IM K d := by
  classical
  let f (P : Set (Point K d)) := if IsInducedMatching P then P.ncard else 0
  obtain ⟨P,_,hP⟩ := Finset.exists_mem_eq_sup' (s := (univ : Finset (Set (Point K d)))) univ_nonempty f
  have hmax : IM K d = f P := by simpa [IM, f, Finset.sup'_eq_sup] using hP
  by_cases h : IsInducedMatching P
  · exact ⟨Pᶜ, (weak_iff_compl_matching _).mpr (by simpa using h), by simp [hmax, f, h]⟩
  · refine ⟨Set.univ, fun p hp => (hp (Set.mem_univ p)).elim, ?_⟩
    simp [hmax, f, h]

theorem weak_lower_iff_IM_upper (B : ℝ) :
    (∀ N : Set (Point K d), IsWeakNikodym N → (Fintype.card K : ℝ)^d - B ≤ N.ncard) ↔
    (IM K d : ℝ) ≤ B := by
  have split (N : Set (Point K d)) : (N.ncard : ℝ) + Nᶜ.ncard = (Fintype.card K : ℝ)^d := by
    have h := N.ncard_add_ncard_compl
    simpa [Point, Nat.card_eq_fintype_card] using (congrArg (fun n : ℕ => (n : ℝ)) h)
  constructor
  · intro all
    obtain ⟨N,hN,hm⟩ := IM_attained_as_weak_complement (K := K) (d := d)
    have h := all N hN
    have eq := split N
    rw [hm] at eq
    linarith
  · intro bound N hN
    have h : (Nᶜ.ncard : ℝ) ≤ IM K d := by exact_mod_cast weak_complement_le_IM N hN
    linarith [split N]

theorem nikodym_of_productIM_lower (hd : 2 ≤ d) (B : ℝ) (hB : 0 < B)
    (large : B ≤ productIM K d) :
    ∃ N : Set (Point K d), IsNikodym N ∧ (N.ncard : ℝ) ≤ (Fintype.card K : ℝ)^d - B := by
  classical
  let f (P : Set (Point K d)) := if IsInducedMatching P ∧ IsProduct K d P then P.ncard else 0
  obtain ⟨P,_,hP⟩ := Finset.exists_mem_eq_sup' (s := (univ : Finset (Set (Point K d)))) univ_nonempty f
  have hmax : productIM K d = f P := by simpa [productIM, f, Finset.sup'_eq_sup] using hP
  rw [hmax] at large
  by_cases h : IsInducedMatching P ∧ IsProduct K d P
  · have hcard : B ≤ P.ncard := by simpa [f, h] using large
    obtain ⟨hmatch,sets,rfl⟩ := h
    refine ⟨_, complement_of_product_matching hd hmatch, ?_⟩
    have part := (Set.pi Set.univ sets).ncard_add_ncard_compl
    have cast : ((Set.pi Set.univ sets).ncard : ℝ) + (Set.pi Set.univ sets)ᶜ.ncard =
        (Fintype.card K : ℝ)^d := by
      simpa [Point, Nat.card_eq_fintype_card] using congrArg (fun n : ℕ => (n:ℝ)) part
    linarith
  · have hzero : B ≤ 0 := by simpa [f,h] using large
    exact False.elim (hB.not_ge hzero)

end Nikodym
