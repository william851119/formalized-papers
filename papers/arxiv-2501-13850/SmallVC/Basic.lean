import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Max

namespace SmallVC
open Finset

variable {α : Type*} [DecidableEq α]

/-- Every member of the family has the indicated cardinality. -/
def Uniform (F : Finset (Finset α)) (k : ℕ) : Prop :=
  ∀ A ∈ F, A.card = k

/-- A subset of A that is absent among the traces of F on A. -/
def Missing (F : Finset (Finset α)) (A B : Finset α) : Prop :=
  B ⊆ A ∧ ∀ X ∈ F, A ∩ X ≠ B

/-- A missing trace of maximum cardinality, as chosen in Section 3. -/
def LargestMissing (F : Finset (Finset α)) (A B : Finset α) : Prop :=
  Missing F A B ∧ ∀ C, Missing F A C → C.card ≤ B.card

theorem not_shatters_iff {F : Finset (Finset α)} {A : Finset α} :
    ¬F.Shatters A ↔ ∃ B, Missing F A B := by
  classical
  simp only [Finset.Shatters, Missing, not_forall, not_exists, not_and, exists_prop]

/-- The uniform-family characterization in the introduction. -/
theorem vcDim_le_iff {F : Finset (Finset α)} {d : ℕ} (hF : Uniform F (d+1)) :
    F.vcDim ≤ d ↔ ∀ A ∈ F, ∃ B, Missing F A B := by
  constructor
  · intro h A hA
    apply not_shatters_iff.mp
    intro sh
    have := sh.card_le_vcDim.trans h
    rw [hF A hA] at this
    omega
  · intro h
    apply Finset.sup_le
    intro S hS
    have sh := mem_shatterer.mp hS
    obtain ⟨A,hA,sub⟩ := sh.exists_superset
    by_contra! big
    have eq := eq_of_subset_of_card_le sub (by rw [hF A hA]; omega)
    exact not_shatters_iff.mpr (h A hA) (eq ▸ sh)

theorem Missing.card_lt {F : Finset (Finset α)} {A B : Finset α} (h : Missing F A B)
    (hA : A ∈ F) : B.card < A.card := by
  apply card_lt_card
  exact ssubset_of_subset_of_ne h.1 fun e => h.2 A hA (by simp [e])

theorem exists_largestMissing {F : Finset (Finset α)} {A : Finset α}
    (h : ∃ B, Missing F A B) : ∃ B, LargestMissing F A B := by
  classical
  let candidates := A.powerset.filter (Missing F A)
  have mem (B) : B ∈ candidates ↔ Missing F A B := by
    simp only [candidates,mem_filter,mem_powerset]
    exact and_iff_right_of_imp fun h => h.1
  obtain ⟨B,hB⟩ := h
  obtain ⟨C,hC,maxC⟩ := candidates.exists_max_image card ⟨B,(mem B).mpr hB⟩
  exact ⟨C,(mem _).mp hC,fun D hD => maxC D ((mem D).mpr hD)⟩

/-- Choose maximum missing traces simultaneously for the whole uniform family. -/
theorem exists_witnesses {F : Finset (Finset α)} {d : ℕ}
    (hF : Uniform F (d+1)) (hVC : F.vcDim ≤ d) :
    ∃ B : Finset α → Finset α, ∀ A ∈ F, LargestMissing F A (B A) := by
  classical
  have h (A : Finset α) (hA : A ∈ F) := exists_largestMissing ((vcDim_le_iff hF).mp hVC A hA)
  exact ⟨fun A => if ha : A ∈ F then (h A ha).choose else ∅,
    fun A ha => by simpa only [dif_pos ha] using (h A ha).choose_spec⟩

/-- A missing d-set belongs to just one member of a (d+1)-uniform family. -/
theorem Missing.unique_superset {F : Finset (Finset α)} {A B X : Finset α} {d : ℕ}
    (hF : Uniform F (d+1)) (hA : A ∈ F) (hX : X ∈ F) (h : Missing F A B)
    (size : B.card = d) (sub : B ⊆ X) : A = X := by
  have contained : B ⊆ A ∩ X := subset_inter h.1 sub
  have strict : B ⊂ A ∩ X := ssubset_of_subset_of_ne contained (h.2 X hX).symm
  have more := card_lt_card strict
  have eq : A ∩ X = A := eq_of_subset_of_card_le inter_subset_left (by rw [hF A hA]; omega)
  exact eq_of_subset_of_card_le (inter_eq_left.mp eq) (by rw [hF A hA,hF X hX])

/-- Claim 3.1. Members sent to maximum-size missing traces cannot collide
with any other member under a map selecting a subset of each member. -/
theorem claim3_1 {F G E : Finset (Finset α)} {d : ℕ} (hF : Uniform F (d+1))
    (sub : G ⊆ F) (φ : Finset α → Finset α) (inside : ∀ A ∈ G, φ A ⊆ A)
    (witness : ∀ A ∈ G, A ∉ E → Missing F A (φ A) ∧ (φ A).card = d)
    (inj : Set.InjOn φ (E : Set (Finset α))) : Set.InjOn φ (G : Set (Finset α)) := by
  intro A hA X hX eq
  by_cases a : A ∈ E
  · by_cases x : X ∈ E
    · exact inj a x eq
    · obtain ⟨miss,size⟩ := witness X hX x
      exact (miss.unique_superset hF (sub hX) (sub hA) size (eq ▸ inside A hA)).symm
  · obtain ⟨miss,size⟩ := witness A hA a
    exact miss.unique_superset hF (sub hA) (sub hX) size (eq.symm ▸ inside X hX)

end SmallVC
