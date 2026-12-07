import ConvexHoles.CriticalFanBlock
import ConvexHoles.CriticalEdge
import ConvexHoles.CriticalOuter

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- The consequence of Lemma 18(i) used in Lemma 20 for five left points
in the union of three consecutive wedges. -/
def ThreeWedgeCap (A B : Finset (Space 2)) (c : Space 2) : Prop :=
  ∀ a∈A,∀ b∈A,∀ u∈A,∀ v∈A,c≠a → c≠b → a≠b → c≠u → c≠v → u≠v →
    planarWedge c u v ⊆ planarWedge c a b →
    (∀x∈A,x∈planarWedge c u v → x=c ∨ x=u ∨ x=v) →
    (A.filter (·∈planarWedge c a b)).card=5 →
    ConvexPosition (A.filter (·∈planarWedge c a b)) →
    (B.filter (·∈planarWedge c u v)).card≤3

/-- A supporting direction pointing toward B has an outer A point behind
the inner center. This excludes that point from every nonterminal wedge. -/
theorem outer_before_center {A B : Finset (Space 2)} {c : Space 2} (ca : c∈A)
    (h : Space 2 →ᵃ[ℝ] ℝ) (apart : ∀x∈A,∀y∈B,h x<h y) :
    ∃ e∈outerIn A B,h e≤h c := by
  let V := A∪B
  let K := convexHull ℝ (V : Set (Space 2))
  by_contra! all
  have outside : K.extremePoints ℝ ⊆ h ⁻¹' Ioi (h c) := by
    intro x xe
    obtain xa|xb := Finset.mem_union.mp (show x∈V from extremePoints_convexHull_subset xe)
    · exact all x (mem_filter.mpr ⟨xa,xe⟩)
    · exact apart c ca x xb
  have extSub : K.extremePoints ℝ ⊆ (V : Set (Space 2)) := extremePoints_convexHull_subset
  have comp : IsCompact K := V.finite_toSet.isCompact_convexHull ℝ
  have hull := closure_convexHull_extremePoints comp (show Convex ℝ K from convex_convexHull ℝ (V:Set (Space 2)))
  have finite := V.finite_toSet.subset extSub
  rw [(finite.isCompact_convexHull ℝ).isClosed.closure_eq] at hull
  have cc : c∈K := subset_convexHull ℝ _ (Finset.mem_union_left B ca)
  rw [←hull] at cc
  exact (lt_irrefl (h c)) (convexHull_min outside (Convex.affine_preimage h (convex_Ioi _)) cc)

/-- Geometric form of Lemma 20. It bounds every inward sector and, when
there are two outer left vertices, the two terminal sectors as well. -/
theorem critical_wedge_cap {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B)) (size : 6≤A.card)
    (h : Space 2 →ᵃ[ℝ] ℝ) (apart : ∀x∈A,∀y∈B,h x<h y)
    (nb : ¬ConvexPosition B) (critical : CriticalSplit A B)
    {c u v : Space 2} (ca : c∈A) (ua : u∈A) (va : v∈A) (cu : c≠u) (cv : c≠v) (uv : u≠v)
    (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (clean : ∀x∈A,x∈planarWedge c u v → x=c ∨ x=u ∨ x=v)
    (eligible : (h c<h u ∧ h c<h v) ∨ 2≤(outerIn A B).card) (eighteen : ThreeWedgeCap A B c) :
    (B.filter (·∈planarWedge c u v)).card≤3 := by
  let X := outerIn A B
  have cnot : c∉X := by
    intro mem
    apply inner
    exact inter_extremePoints_subset_extremePoints_of_subset
      (convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr (Finset.subset_union_left (s₁:=A) (s₂:=B))))
      ⟨subset_convexHull ℝ _ ca,(mem_filter.mp mem).2⟩
  by_cases outside : ∃e∈X,e∉planarWedge c u v
  · obtain ⟨e,eX,away⟩ := outside
    obtain ⟨ea,ee⟩ := mem_filter.mp eX
    have dis : e∉B := fun eb => (lt_irrefl _) (apart e ea e eb)
    have er := (critical e (mem_union_left B ea) ee).resolve_right (by simpa [erase_eq_of_notMem dis] using nb)
    have ce : c≠e := fun eq => cnot (eq ▸ eX)
    obtain ⟨a,aa,b,ba,ac,bc,ab,sub,count,cx⟩ := critical_three_wedge_block
      (generalPosition_subset gp Finset.subset_union_left) size ca ea ua va ce cu cv uv inner er away clean
    exact eighteen a aa b ba u ua v va ac.symm bc.symm ab cu cv uv sub clean count cx
  push_neg at outside
  have many : 2≤X.card := by
    rcases eligible with ⟨hu,hv⟩|two
    · obtain ⟨e,eX,behind⟩ := outer_before_center ca h apart
      have ec : e≠c := fun eq => cnot (eq ▸ eX)
      obtain eu|ev := (clean e (mem_filter.mp eX).1 (outside e eX)).resolve_left ec
      · exact False.elim (hu.not_ge (eu ▸ behind))
      · exact False.elim (hv.not_ge (ev ▸ behind))
    · exact two
  have sub : X⊆{u,v} := by
    intro x hx
    have neq : x≠c := fun eq => cnot (eq ▸ hx)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      (clean x (mem_filter.mp hx).1 (outside x hx)).resolve_left neq
  have eq : X={u,v} := Finset.eq_of_subset_of_card_le sub (Finset.card_le_two.trans many)
  have uX : u∈X := eq ▸ Finset.mem_insert_self ..
  have vX : v∈X := eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have dis := critical_edge_wedge gp h apart ua va ca uv cu.symm cv.symm
    (mem_filter.mp uX).2 (mem_filter.mp vX).2 (fun x xa xe => by
      have mem : x∈X := mem_filter.mpr ⟨xa,xe⟩
      simpa only [Finset.mem_insert,Finset.mem_singleton] using sub mem)
  have empty : B.filter (·∈planarWedge c u v)=∅ := filter_eq_empty_iff.mpr
    fun x xb w => Set.disjoint_left.mp dis w xb
  rw [empty,Finset.card_empty]
  decide

end
end ConvexHoles
