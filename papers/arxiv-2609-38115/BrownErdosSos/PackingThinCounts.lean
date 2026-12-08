import BrownErdosSos.PackingShortCycles
import BrownErdosSos.ColorRegularity
import BrownErdosSos.PackingThinSelection
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] {r t k n : ℕ} {S : Seed V r t}

def rootScope (S : Seed V r t) (E : Family V W) (p : Finset W) :=
  E.filter (fun f=>p∈relabel f S.J)

def copies (S : Seed V r t) (blue : Graph (Fin n)) : Family V (Fin n) :=
  univ.filter (Admissible S blue)

theorem rootScope_copies (S : Seed V r t) (blue : Graph (Fin n)) (p : Finset (Fin n)) :
    rootScope S (copies S blue) p=(roots S p).filter (Admissible S blue) := by
  ext; simp [rootScope,copies,roots,and_comm]

theorem reserved_blue {blue : Graph W} {f : V↪W} (ok : Admissible S blue f) :
    relabel f S.J⊆blue := by
  intro p hp
  exact (ok p (reserved_data hp).1 (reserved_data hp).2).mp hp

theorem root_sum {blue : Graph W} {E : Family V W} (ok : ∀f∈E,Admissible S blue f) :
    ∑p∈blue,(rootScope S E p).card=E.card*S.J.card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (p : Finset W) (f : V↪W)=>p∈relabel f S.J) (s:=blue) (t:=E)
  calc
    _ = ∑ f∈E,(blue.filter (fun p=>p∈relabel f S.J)).card := h
    _ = ∑ _f∈E,S.J.card := by
      apply sum_congr rfl
      intro f hf
      have eq : blue.filter (fun p=>p∈relabel f S.J)=relabel f S.J := by
        ext p; simp only [mem_filter]; exact and_iff_right_of_imp (fun z=>reserved_blue (ok f hf) z)
      simp [eq]
    _ = _ := by simp

def conflictsOf (S : Seed V r t) (k j : ℕ) (E : Family V W) :=
  E.powerset.filter (fun Q=>Q.card=j ∧ minimalConflict S k Q)

def hazardsOf (t j : ℕ) (E : Family V W) :=
  E.powerset.filter (fun Q=>Q.card=j ∧ Dense t Q)

private theorem conflict_labels {Q : Family V W} (fit : t≤r) (ht : 0<t)
    (strict : StrictFree S.E (r-t) t k) (bad : minimalConflict S k Q) (three : 3≤Q.card) :
    (labels Q).card≤(Fintype.card V-t)*Q.card+t := by
  obtain ⟨f,hf⟩ := card_pos.mp (by omega : 0<Q.card)
  have sf : {f}⊆Q := singleton_subset_iff.mpr hf
  have proper : {f}⊂Q := Finset.ssubset_iff_subset_ne.mpr ⟨sf,fun eq=>by have z := congrArg card eq; simp at z; omega⟩
  have b := extension_bound fit ht strict bad three proper (singleton_nonempty f)
  have sum := card_sdiff_add_card_eq_card (labels_mono' sf)
  have m := copy_dimension S fit
  rw [card_sdiff_of_subset sf,card_singleton] at b
  rw [labels_singleton] at b sum
  have single : (supportOf f).card=Fintype.card V := by simp [supportOf]
  let d := Fintype.card V-t
  have budget : (Q.card-1)*Fintype.card V=d*(Q.card-1)+(Q.card-1)*t := by
    dsimp [d]; rw [Nat.mul_comm (Fintype.card V-t),←Nat.mul_add,Nat.sub_add_cancel m]
  have total : d*Q.card=d*(Q.card-1)+d := by rw [←Nat.mul_succ,show (Q.card-1).succ=Q.card by omega]
  change _≤d*Q.card+t
  rw [budget] at b
  dsimp only [d] at *
  omega

theorem conflicts_count (E : Family V (Fin n)) (pos : 0<n) {j} (three : 3≤j) (fit : t≤r) (ht : 0<t)
    (strict : StrictFree S.E (r-t) t k) :
    let R := (Fintype.card V-t)*j+t
    (conflictsOf S k j E).card≤coefficient (Fintype.card V) 0 R*n^R := by
  dsimp only
  have count := rooted_count (conflictsOf S k j E) ∅ ((Fintype.card V-t)*j+t) (by simpa using pos) (by
    intro Q h
    obtain ⟨size,bad⟩ := (mem_filter.mp h).2
    simpa [labels,size] using conflict_labels fit ht strict bad (by omega))
  simpa [coefficient] using count

theorem hazards_count (E : Family V (Fin n)) (pos : 0<n) (j t : ℕ) :
    let R := (Fintype.card V-t)*j+t-1
    (hazardsOf t j E).card≤coefficient (Fintype.card V) 0 R*n^R := by
  dsimp only
  have count := rooted_count (hazardsOf t j E) ∅ ((Fintype.card V-t)*j+t-1) (by simpa using pos) (by
    intro Q h
    obtain ⟨size,bad⟩ := (mem_filter.mp h).2
    have bound : (labels Q).card≤(Fintype.card V-t)*j+t-1 := by
      unfold Dense at bad; rw [size] at bad; omega
    simpa [labels] using bound)
  simpa [coefficient] using count

def costs (S : Seed V r t) (k M C D : ℕ) (blue : Graph W) (E : Family V W) :
    Thin.Costs (V↪W) (Finset W) where
  resources := blue
  scope := rootScope S E
  levels := Icc 3 k
  families := fun j=>conflictsOf S k j E
  cap := fun j=>C*D^(j-1)
  sizes := Icc 1 M
  hazards := fun j=>hazardsOf t j E

end
end BrownErdosSos.Packing
