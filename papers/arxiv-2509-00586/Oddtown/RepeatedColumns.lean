import Oddtown.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

namespace Oddtown
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The column of a vertex in the incidence matrix of a family. -/
def column (F : Finset (Finset α)) (x : α) : Finset (Finset α) := F.filter (x∈·)

def columnCount (F : Finset (Finset α)) : ℕ := (univ.image (column F)).card

/-- Refining two partitions by equal columns produces a common class
of size at least the ground size divided by the product of the counts. -/
theorem common_columns [Nonempty α] (F G : Finset (Finset α)) :
    ∃ S : Finset α, Fintype.card α ≤ columnCount F * columnCount G * S.card ∧
      ∀ A∈F∪G, S⊆A ∨ Disjoint S A := by
  let t (x : α) := (column F x,column G x)
  let T := univ.image t
  let fiber (z : Finset (Finset α) × Finset (Finset α)) := univ.filter (t · = z)
  have non : T.Nonempty := univ_nonempty.image _
  obtain ⟨z,hz,maximal⟩ := T.exists_max_image (fun y => (fiber y).card) non
  have pairs : T ⊆ (univ.image (column F)) ×ˢ (univ.image (column G)) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ x),mem_image_of_mem _ (mem_univ x)⟩
  have count : Fintype.card α ≤ T.card * (fiber z).card := by
    calc Fintype.card α = ∑ y∈T,(fiber y).card := by
           rw [← card_univ (α:=α)]
           exact card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem t hx)
         _ ≤ ∑ _∈T,(fiber z).card := sum_le_sum (fun y hy => maximal y hy)
         _ = _ := by simp
  have bound := card_le_card pairs
  rw [card_product] at bound
  refine ⟨fiber z,count.trans (Nat.mul_le_mul_right _ bound),?_⟩
  intro A ha
  by_cases contained : fiber z ⊆ A
  · exact Or.inl contained
  · right
    obtain ⟨x,hx,xa⟩ := Finset.not_subset.mp contained
    refine disjoint_left.mpr (fun y hy ya => xa ?_)
    have eq : t y=t x := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
    rcases mem_union.mp ha with af|ag
    · have yc : A∈column F y := mem_filter.mpr ⟨af,ya⟩
      have first : column F y=column F x := congrArg Prod.fst eq
      exact (mem_filter.mp (show A∈column F x from first ▸ yc)).2
    · have yc : A∈column G y := mem_filter.mpr ⟨ag,ya⟩
      have second : column G y=column G x := congrArg Prod.snd eq
      exact (mem_filter.mp (show A∈column G x from second ▸ yc)).2

/-- Deleting a multiple of the modulus from an entire repeated-column
class preserves self and mutual residues, and cannot identify two rows. -/
theorem erase_columns {ℓ : ℕ} {F : Finset (Finset α)} (odd : IsOddtown ℓ F)
    {D : Finset α} (multiple : ℓ∣D.card) (same : ∀ A∈F, D⊆A ∨ Disjoint D A) :
    let R := F.image (fun A => A \ D)
    IsOddtown ℓ R ∧ R.card=F.card ∧ ∀ X∈R, X⊆Dᶜ := by
  classical
  let erase (A : Finset α) := A \ D
  have preserve {A : Finset α} (h : D⊆A ∨ Disjoint D A) : ℓ∣(erase A).card ↔ ℓ∣A.card := by
    have add := card_sdiff_add_card_inter A D
    have div : ℓ∣(A∩D).card := by
      rcases h with sub|dis
      · simpa only [inter_eq_right.mpr sub] using multiple
      · simp [disjoint_iff_inter_eq_empty.mp dis.symm]
    rw [←add]
    exact Nat.dvd_add_iff_left div
  have cap (A X : Finset α) : erase (A∩X) = erase A ∩ erase X := by
    ext y
    simp [erase,and_assoc,and_left_comm,and_comm]
  have both (A) (ha : A∈F) (X) (hx : X∈F) : D⊆A∩X ∨ Disjoint D (A∩X) := by
    rcases same A ha with a|a
    · rcases same X hx with x|x
      · exact Or.inl (subset_inter a x)
      · exact Or.inr (x.mono_right inter_subset_right)
    · exact Or.inr (a.mono_right inter_subset_left)
  have inj : Set.InjOn erase (F : Set _) := by
    intro A ha X hx eq
    by_contra ne
    have inter := (preserve (both A ha X hx)).mpr (odd.2 A ha X hx ne)
    rw [cap,←eq,inter_self] at inter
    exact odd.1 A ha ((preserve (same A ha)).mp inter)
  refine ⟨⟨?_,?_⟩,card_image_of_injOn inj,?_⟩
  · intro Y hy
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
    exact fun dv => odd.1 A ha ((preserve (same A ha)).mp dv)
  · intro Y hy Z hz ne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    rw [show (A\D)∩(X\D)=erase (A∩X) from (cap A X).symm]
    exact (preserve (both A ha X hx)).mpr (odd.2 A ha X hx (fun h => ne (congrArg erase h)))
  · intro X hx y hy
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    exact mem_compl.mpr (mem_sdiff.mp hy).2

end
end Oddtown
