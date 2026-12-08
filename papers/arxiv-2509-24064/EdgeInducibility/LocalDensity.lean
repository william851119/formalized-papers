import EdgeInducibility.LocalSubstitution
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat

namespace EdgeInducibility.LocalGraph
open Finset Filter
open scoped Classical
noncomputable section
variable {U V W : Type*}

def restrict (H : LocalGraph W) (S : Finset W) := H.clone (fun x:S=>x.val)

def Iso.refl (G : LocalGraph V) : Iso G G where
  vertex := Equiv.refl _
  signs _ := Equiv.refl _
  preserves _ _ _ _ := rfl

def Iso.symm {G : LocalGraph V} {H : LocalGraph W} (e : Iso G H) : Iso H G where
  vertex := e.vertex.symm
  signs w := (e.signs (e.vertex.symm w)).symm
  preserves u v i j := by
    symm
    simpa using e.preserves (e.vertex.symm u) (e.vertex.symm v)
      ((e.signs (e.vertex.symm u)).symm i) ((e.signs (e.vertex.symm v)).symm j)

def Iso.trans {G : LocalGraph U} {H : LocalGraph V} {K : LocalGraph W}
    (e : Iso G H) (f : Iso H K) : Iso G K where
  vertex := e.vertex.trans f.vertex
  signs u := (e.signs u).trans (f.signs (e.vertex u))
  preserves u v i j := (e.preserves u v i j).trans (f.preserves _ _ _ _)

def empty (W : Type*) : LocalGraph W where
  mult _ _ := 0
  symm _ _ := rfl
  loopless _ _ _ := rfl

theorem empty_acyclic : (empty W).Acyclic := by
  rintro ⟨k,v,o,a,edge,_⟩
  exact (Nat.lt_irrefl 0) (edge 0)

/-- The unlabelled induced copies counted in Definition 4.11. -/
def copySets [Fintype V] [Fintype W] (G : LocalGraph V) (H : LocalGraph W) : Finset (Finset W) :=
  ((univ : Finset W).powersetCard (Fintype.card V)).filter (fun S=>Nonempty (Iso G (H.restrict S)))

@[simp] theorem mem_copySets [Fintype V] [Fintype W] {G : LocalGraph V} {H : LocalGraph W}
    {S : Finset W} : S∈copySets G H ↔ Nonempty (Iso G (H.restrict S)) := by
  constructor
  · exact fun h=>(mem_filter.mp h).2
  · rintro ⟨e⟩
    have card : S.card=Fintype.card V := by simpa using Fintype.card_congr e.vertex.symm
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card⟩,⟨e⟩⟩

def copies [Fintype V] [Fintype W] (G : LocalGraph V) (H : LocalGraph W) := (copySets G H).card

theorem copies_le_choose [Fintype V] [Fintype W] (G : LocalGraph V) (H : LocalGraph W) :
    copies G H ≤ (Fintype.card W).choose (Fintype.card V) := by
  unfold copies
  simpa only [card_powersetCard,card_univ] using
    (card_le_card (filter_subset _ ((univ : Finset W).powersetCard (Fintype.card V))) :
      (copySets G H).card≤_)

def counts [Fintype V] (G : LocalGraph V) (n : ℕ) (acyclicOnly : Bool) : Set ℕ :=
  {c | ∃ H : LocalGraph (Fin n), (acyclicOnly=true → H.Acyclic) ∧ copies G H=c}

def extremum [Fintype V] (G : LocalGraph V) (n : ℕ) (acyclicOnly : Bool) := sSup (G.counts n acyclicOnly)

theorem counts_bounded [Fintype V] (G : LocalGraph V) (n : ℕ) (a : Bool) : BddAbove (G.counts n a) := by
  refine ⟨n.choose (Fintype.card V),?_⟩
  rintro _ ⟨H,_,rfl⟩
  simpa using copies_le_choose G H

theorem extremum_attained [Fintype V] (G : LocalGraph V) (n : ℕ) (a : Bool) :
    ∃ H : LocalGraph (Fin n), (a=true → H.Acyclic) ∧ copies G H=G.extremum n a :=
  Nat.sSup_mem (show (G.counts n a).Nonempty from ⟨_,empty _,fun _=>empty_acyclic,rfl⟩)
    (G.counts_bounded n a)

theorem count_le_extremum [Fintype V] (G : LocalGraph V) {n : ℕ} (a : Bool) (H : LocalGraph (Fin n))
    (allowed : a=true → H.Acyclic) : copies G H≤G.extremum n a :=
  le_csSup (G.counts_bounded n a) ⟨H,allowed,rfl⟩

theorem extremum_le_choose [Fintype V] (G : LocalGraph V) (n : ℕ) (a : Bool) :
    G.extremum n a ≤ n.choose (Fintype.card V) := by
  obtain ⟨H,_,eq⟩ := G.extremum_attained n a
  rw [←eq]
  simpa using copies_le_choose G H

/-- Definition 4.11. Choosing true restricts the host to acyclic local digraphs. -/
def inducibility [Fintype V] (G : LocalGraph V) (acyclicOnly : Bool) : ℝ :=
  limsup (fun n:ℕ=>(G.extremum n acyclicOnly:ℝ)/(n.choose (Fintype.card V))) atTop

end
end EdgeInducibility.LocalGraph
