import Oddtown.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Oddtown
open Finset Submodule Module
open scoped Classical
noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]

/-- Restriction to at most dim V coordinates distinguishes points of V. -/
theorem pivot_coordinates (V : Submodule K (ι→K)) :
    ∃ I : Finset ι, I.card ≤ finrank K V ∧
      ∀ x y : V, (∀ i∈I, x.val i=y.val i) → x=y := by
  let ev (i : ι) : Module.Dual K V := (LinearMap.proj i).comp V.subtype
  obtain ⟨κ,a,inj,same,ind⟩ := exists_linearIndependent' K ev
  letI : Finite κ := Finite.of_injective a inj
  letI : Fintype κ := Fintype.ofFinite κ
  let I := (univ : Finset κ).image a
  have size : I.card=Fintype.card κ := by simp [I,card_image_of_injective _ inj]
  refine ⟨I,?_,?_⟩
  · rw [size,← Subspace.dual_finrank_eq (K:=K) (V:=V)]
    exact ind.fintype_card_le_finrank
  · intro x y eq
    apply Subtype.ext
    funext i
    have hi : ev i ∈ span K (Set.range (ev ∘ a)) := by
      rw [same]; exact subset_span (Set.mem_range_self i)
    have all (f : Module.Dual K V) (hf : f∈span K (Set.range (ev ∘ a))) : f x=f y := by
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨j,rfl⟩ := hf
        exact eq (a j) (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
      | zero => rfl
      | add f g _ _ ef eg => simp [ef,eg]
      | smul r f _ ef => simp [ef]
    exact all (ev i) hi

variable [DecidableEq ι]

/-- Lemma 3.2. Characteristic vectors in a d-dimensional subspace give
at most 2^d different subsets, over every field. -/
theorem cube_bound_of_mem (V : Submodule K (ι→K)) (F : Finset (Finset ι))
    (mem : ∀ A∈F, indicator K A ∈ V) : F.card ≤ 2^finrank K V := by
  obtain ⟨I,dim,pivot⟩ := pivot_coordinates V
  have bound : F.card ≤ I.powerset.card := by
    apply card_le_card_of_injOn (fun A => A∩I)
    · intro A _; exact mem_powerset.mpr inter_subset_right
    · intro A a B b eq
      have vector := pivot ⟨_,mem A a⟩ ⟨_,mem B b⟩ (by
        intro i hi
        change A∩I=B∩I at eq
        have h : i∈A∩I ↔ i∈B∩I := by rw [eq]
        simp only [mem_inter,and_iff_left hi] at h
        change indicator K A i=indicator K B i
        simp only [indicator,h])
      have row : indicator K A=indicator K B := congrArg Subtype.val vector
      ext i
      have at_i := congrFun row i
      by_cases h : i∈A <;> by_cases h' : i∈B <;> simp_all [indicator]
  rw [card_powerset] at bound
  exact bound.trans (Nat.pow_le_pow_right (by decide) dim)

theorem cube_bound (K : Type*) [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) :
    F.card ≤ 2^finrank K (span K (Set.range (fun A : F => indicator K A.val))) :=
  cube_bound_of_mem _ _ (fun A h => subset_span ⟨⟨A,h⟩,rfl⟩)

end
end Oddtown
