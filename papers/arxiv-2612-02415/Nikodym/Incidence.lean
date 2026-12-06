import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi

/-! Point-line incidences and the two Nikodym conventions in §1 of arXiv:2612.02415v1. -/

namespace Nikodym

abbrev Point (K : Type*) (d : ℕ) := Fin d → K

variable {K : Type*} [Field K] {d : ℕ}

/-- A line is counted as a set of points. The nonzero direction excludes singleton parametrizations. -/
abbrev Line (K : Type*) [Field K] (d : ℕ) :=
  {L : Set (Point K d) // ∃ p v : Point K d, v ≠ 0 ∧ L = Set.range (fun t : K => p + t • v)}

def IsNikodym (N : Set (Point K d)) : Prop :=
  ∀ p, ∃ L : Line K d, p ∈ L.val ∧ ∀ x ∈ L.val, x ≠ p → x ∈ N

def IsWeakNikodym (N : Set (Point K d)) : Prop :=
  ∀ p ∉ N, ∃ L : Line K d, p ∈ L.val ∧ ∀ x ∈ L.val, x ≠ p → x ∈ N

/-- The line assigned to each distinguished point is incident to that point
and to no other distinguished point. Its image is the set of lines of the matching. -/
def IsInducedMatching (P : Set (Point K d)) : Prop :=
  ∃ lines : P → Line K d, Function.Injective lines ∧
    ∀ p x : P, x.val ∈ (lines p).val ↔ x = p

theorem weak_iff_compl_matching (N : Set (Point K d)) :
    IsWeakNikodym N ↔ IsInducedMatching Nᶜ := by
  classical
  constructor
  · intro weak
    let lines (p : ↥(Nᶜ)) := (weak p.val p.property).choose
    have incidence (p x : ↥(Nᶜ)) : x.val ∈ (lines p).val ↔ x = p := by
      obtain ⟨hp,others⟩ := (weak p.val p.property).choose_spec
      constructor
      · intro hx
        by_contra h
        exact x.property (others _ hx (fun he => h (Subtype.ext he)))
      · rintro rfl
        exact hp
    refine ⟨lines, ?_, incidence⟩
    intro p x he
    apply (incidence x p).mp
    rw [← he]
    exact (incidence p p).mpr rfl
  · rintro ⟨lines,_,incidence⟩ p hp
    let p' : ↥(Nᶜ) := ⟨p,hp⟩
    refine ⟨lines p', (incidence p' p').mpr rfl, ?_⟩
    intro x hx hxp
    by_contra hn
    exact hxp (congrArg Subtype.val ((incidence p' ⟨x,hn⟩).mp hx))

theorem complement_of_product_matching {P : Fin d → Set K} (hd : 2 ≤ d)
    (matching : IsInducedMatching (Set.pi Set.univ P)) :
    IsNikodym (Set.pi Set.univ P)ᶜ := by
  classical
  let S := Set.pi Set.univ P
  change IsInducedMatching S at matching
  have weak : IsWeakNikodym Sᶜ := (weak_iff_compl_matching _).mpr (by simpa using matching)
  intro p
  by_cases hp : p ∈ S
  · exact weak p (by simpa using hp)
  · obtain ⟨i, hi⟩ : ∃ i, p i ∉ P i := by simpa [S, Set.mem_pi] using hp
    letI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
    obtain ⟨j,hji⟩ := exists_ne i
    let v : Point K d := Pi.single j 1
    have hn : v ≠ 0 := by
      intro h
      have eq := congrFun h j
      simp [v] at eq
    let L : Line K d := ⟨Set.range (fun t : K => p + t • v), p, v, hn, rfl⟩
    refine ⟨L, ⟨0, by simp⟩, ?_⟩
    rintro x ⟨t,rfl⟩ _
    intro inside
    apply hi
    have hv : v i = 0 := by simp [v, Pi.single_eq_of_ne hji.symm]
    simpa [hv] using inside i (Set.mem_univ i)

end Nikodym
