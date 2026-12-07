import SmallVC.FirstPart
import SmallVC.IntersectingPairs

namespace SmallVC
open Finset
variable {α : Type*} [DecidableEq α]

/-- The fiber over the outside (d−1)-set C in Claim 3.9. -/
def coreGroup (F : Finset (Finset α)) (w : Finset α → Finset α) (J : Finset α)
    (d : ℕ) (C : Finset α) :=
  (partFour F w J d ∪ partFive F w J d).filter fun A => w A \ J = C

theorem group_mem_family {F : Finset (Finset α)} {w : Finset α → Finset α}
    {A J C : Finset α} {d : ℕ} (h : A ∈ coreGroup F w J d C) : A ∈ F := by
  rcases mem_union.mp (mem_filter.mp h).1 with f|f <;> exact (mem_filter.mp f).1

private theorem outside_eq {A W J : Finset α} (inside : W ⊆ A) (contains : A \ J ⊆ W) :
    A \ J = W \ J := by
  ext x
  simp only [mem_sdiff]
  exact ⟨fun ⟨a,j⟩ => ⟨contains (mem_sdiff.mpr ⟨a,j⟩),j⟩,fun ⟨w,j⟩ => ⟨inside w,j⟩⟩

theorem coreGroup_size {F : Finset (Finset α)} {w : Finset α → Finset α}
    {A J : Finset α} {d : ℕ} (uniform : Uniform F (d+1))
    (missing : ∀ X∈F, Missing F X (w X)) (h : A ∈ partFour F w J d ∪ partFive F w J d) :
    (w A \ J).card = d-1 := by
  rcases mem_union.mp h with four|five
  · exact (mem_filter.mp four).2.2.2
  · obtain ⟨af,two,contains⟩ := mem_filter.mp five
    rw [← outside_eq (missing A af).1 contains]
    have := card_sdiff_add_card_inter A J
    have := uniform A af
    omega

theorem coreGroup_small {F : Finset (Finset α)} {w : Finset α → Finset α}
    {A C J : Finset α} {d : ℕ} (missing : ∀ X∈F, Missing F X (w X))
    (h : A ∈ coreGroup F w J d C) (small : w A = C) :
    (A ∩ J).card = 2 ∧ A = C ∪ (A ∩ J) := by
  obtain ⟨parts,core⟩ := mem_filter.mp h
  rcases mem_union.mp parts with four|five
  · have apart : Disjoint (w A) J := small ▸ core ▸ disjoint_sdiff_self_left
    have one := (mem_filter.mp four).2.2.1
    rw [Finset.disjoint_iff_inter_eq_empty.mp apart,card_empty] at one
    contradiction
  · obtain ⟨af,two,contains⟩ := mem_filter.mp five
    have eq := (outside_eq (missing A af).1 contains).trans core
    refine ⟨two,?_⟩
    ext x
    by_cases j : x∈J <;> simp [←eq,j]

theorem coreGroup_large {F : Finset (Finset α)} {w : Finset α → Finset α}
    {A C J : Finset α} {d : ℕ} (hd : 0 < d) (uniform : Uniform F (d+1))
    (missing : ∀ X∈F, Missing F X (w X)) (h : A ∈ coreGroup F w J d C) (large : w A ≠ C) :
    ∃ j ∈ J, w A = insert j C ∧ (w A).card = d := by
  obtain ⟨parts,core⟩ := mem_filter.mp h
  have af := group_mem_family h
  have less := (missing A af).card_lt af
  rw [uniform A af] at less
  have csize := coreGroup_size uniform missing parts
  have someJ : (w A ∩ J).Nonempty := by
    by_contra! no
    have apart := Finset.disjoint_iff_inter_eq_empty.mpr no
    exact large ((sdiff_eq_left.mpr apart).symm.trans core)
  have count := card_sdiff_add_card_inter (w A) J
  have pos := card_pos.mpr someJ
  have one : (w A ∩ J).card = 1 := by omega
  obtain ⟨j,only⟩ := card_eq_one.mp one
  have jm : j∈w A ∩ J := only ▸ mem_singleton_self j
  refine ⟨j,(mem_inter.mp jm).2,?_,by omega⟩
  ext x
  by_cases xj : x∈J
  · have xc : x∉C := fun xc => (mem_sdiff.mp (core ▸ xc)).2 xj
    simp only [mem_insert,xc,or_false]
    exact ⟨fun wx => mem_singleton.mp (only ▸ mem_inter.mpr ⟨wx,xj⟩),fun eq => eq ▸ (mem_inter.mp jm).1⟩
  · have ne : x≠j := fun e => xj (e ▸ (mem_inter.mp jm).2)
    simp [←core,ne,xj]

end SmallVC
