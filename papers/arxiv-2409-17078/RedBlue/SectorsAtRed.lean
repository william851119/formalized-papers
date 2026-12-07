import RedBlue.RadialEdges
import RedBlue.Counting

namespace RedBlue
open ConvexHoles Finset Set
open scoped Classical
noncomputable section

/-- In circular angular order an occupied gap between red rays is
represented by the first blue ray after its red boundary. -/
def RadialPath.occupied {S : Finset Point} {r : Point} (P : RadialPath S r) (R B : Finset Point) :=
  (range (S.erase r).card).filter fun i =>
    P.point i∈B ∧ P.point (if i=0 then (S.erase r).card-1 else i-1)∈R

def blueSectorCount {R B : Finset Point} (gp : GeneralPosition (R∪B)) (r : Point) (hr : r∈R) : ℕ :=
  ((exists_radial_path gp (mem_union_left B hr)).some.occupied R B).card

private theorem edge_at_red {R B : Finset Point} {r : Point} (P : RadialPath (R∪B) r)
    (hr : r∈R) (dis : Disjoint R B) {j : ℕ} (next : j+1<((R∪B).erase r).card)
    (colors : (P.point j∈R ∧ P.point (j+1)∈B) ∨ (P.point j∈B ∧ P.point (j+1)∈R)) :
    P.edge j∈incident R B univ r := by
  have v : j<((R∪B).erase r).card := by omega
  have a := (mem_erase.mp (P.point_in v)).1
  have b := (mem_erase.mp (P.point_in next)).1
  refine mem_filter.mpr ⟨?_,by simp [RadialPath.edge]⟩
  rcases colors with ⟨red,blue⟩|⟨blue,red⟩
  · have same : P.edge j = {P.point (j+1),r,P.point j} := by ext x; simp [RadialPath.edge]; tauto
    have clean := same ▸ P.edge_clean next
    rw [same]
    exact triangle_of_colors dis blue hr red a.symm (subset_univ _) clean
  · have same : P.edge j = {P.point j,r,P.point (j+1)} := by ext x; simp [RadialPath.edge]; tauto
    have clean := same ▸ P.edge_clean next
    rw [same]
    exact triangle_of_colors dis blue hr red b.symm (subset_univ _) clean

/-- Each blue run has a mixed consecutive pair spanning an empty triangle.
For a run starting across the cut, use the mixed pair at its other end. -/
theorem occupied_le_incident {R B : Finset Point} {r : Point} (hr : r∈R) (dis : Disjoint R B)
    (P : RadialPath (R∪B) r) : (P.occupied R B).card ≤ (incident R B univ r).card := by
  let D := (R∪B).erase r
  have pick (i : ℕ) (hi : i∈P.occupied R B) :
      ∃ j, j+1<D.card ∧ P.edge j∈incident R B univ r ∧
        (i=0 → P.point (j+1)∈R) ∧ (i≠0 → j+1=i) := by
    obtain ⟨inD,blue,prev⟩ := mem_filter.mp hi
    have ic : i<D.card := mem_range.mp inD
    by_cases z : i=0
    · subst i
      change P.point (D.card-1)∈R at prev
      let red := (range D.card).filter (fun k => P.point k∈R)
      have non : red.Nonempty := ⟨D.card-1,mem_filter.mpr ⟨mem_range.mpr (by omega),prev⟩⟩
      let k := red.min' non
      have kr : k∈red := min'_mem ..
      have key : P.point k∈R := (mem_filter.mp kr).2
      have kpos : 0<k := Nat.pos_of_ne_zero (fun h => Finset.disjoint_left.mp dis (h ▸ key) blue)
      have span : k-1+1=k := by omega
      have klen : k<D.card := mem_range.mp (mem_filter.mp kr).1
      have old : k-1<D.card := by omega
      have notred : P.point (k-1)∉R := by
        intro h
        have bound : k ≤ k-1 := min'_le red _ (mem_filter.mpr ⟨mem_range.mpr old,h⟩)
        omega
      have prevBlue := (mem_union.mp (mem_erase.mp (P.point_in old)).2).resolve_left notred
      refine ⟨k-1,span ▸ klen,edge_at_red P hr dis (span ▸ klen) (Or.inr ⟨prevBlue,span ▸ key⟩),
        fun _ => span ▸ key,by simp⟩
    · rw [if_neg z] at prev
      have span : i-1+1=i := by omega
      exact ⟨i-1,span ▸ ic,edge_at_red P hr dis (span ▸ ic) (Or.inl ⟨prev,span ▸ blue⟩),
        fun q => False.elim (z q), fun _ => span⟩
  let j (i : ℕ) := if h : i∈P.occupied R B then (pick i h).choose else 0
  have spec (i : ℕ) (h : i∈P.occupied R B) :
      j i+1<D.card ∧ P.edge (j i)∈incident R B univ r ∧
        (i=0 → P.point (j i+1)∈R) ∧ (i≠0 → j i+1=i) := by
    simpa [j,h] using (pick i h).choose_spec
  refine card_le_card_of_injOn (fun i => P.edge (j i)) (fun i hi => (spec i hi).2.1) ?_
  intro a ha b hb eq
  have A := spec a ha
  have B := spec b hb
  have same := P.edge_injective A.1 B.1 eq
  by_cases az : a=0 <;> by_cases bz : b=0
  · exact az.trans bz.symm
  · have red := A.2.2.1 az
    rw [same,B.2.2.2 bz] at red
    exact (Finset.disjoint_left.mp dis red (mem_filter.mp hb).2.1).elim
  · have red := B.2.2.1 bz
    rw [←same,A.2.2.2 az] at red
    exact (Finset.disjoint_left.mp dis red (mem_filter.mp ha).2.1).elim
  · rw [← A.2.2.2 az,← B.2.2.2 bz,same]

theorem red_pivot_bound {R B : Finset Point} (gp : GeneralPosition (R∪B))
    (dis : Disjoint R B) {r : Point} (hr : r∈R) :
    blueSectorCount gp r hr ≤ (incident R B univ r).card :=
  occupied_le_incident hr dis _

end
end RedBlue
