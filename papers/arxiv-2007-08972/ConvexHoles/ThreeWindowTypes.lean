import ConvexHoles.CriticalWedgeCap

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The direct three-sector conclusion of Lemma 18(i). -/
def ThreeWindowBound (A B : Finset (Space 2)) (c : Space 2) : Prop :=
  ∀ a∈A,∀ b∈A,∀ u∈A,∀ v∈A,c≠a → c≠b → a≠b → c≠u → c≠v → u≠v →
    planarWedge c u v ⊆ planarWedge c a b →
    (∀x∈A,x∈planarWedge c u v → x=c ∨ x=u ∨ x=v) →
    (A.filter (·∈planarWedge c a b)).card=5 →
    ConvexPosition (A.filter (·∈planarWedge c a b)) →
    4≤(B.filter (·∈planarWedge c a b)).card →
    (B.filter (·∈planarWedge c u v)).card≤2

/-- If a single wedge contained at least four points, so would its
three-sector window. This is the form of Lemma 18 used by Lemma 20. -/
theorem three_wedge_cap_of_bound {A B : Finset (Space 2)} {c : Space 2}
    (bound : ThreeWindowBound A B c) : ThreeWedgeCap A B c := by
  intro a aa b ba u ua v va ac bc ab cu cv uv sub adjacent sz cvx
  by_contra! rich
  have incl : B.filter (·∈planarWedge c u v) ⊆ B.filter (·∈planarWedge c a b) :=
    fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,sub (mem_filter.mp hx).2⟩
  have := bound a aa b ba u ua v va ac bc ab cu cv uv sub adjacent sz cvx
    (Nat.le_trans rich (card_le_card incl))
  omega

end
end ConvexHoles
