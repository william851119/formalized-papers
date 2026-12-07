import ConvexHoles.HexagonFanEndpointGeometry

namespace ConvexHoles.Hexagon.LayeredFan
open Finset
open scoped Classical
noncomputable section

/-- When the two points of the first sector are exclusive and the next
sector is nonempty, its apex and the first supporting edge enclose the
first apex. This is the first endpoint of the replacement in Lemma 2. -/
theorem first_end_triangle {b c : ℕ} [NeZero b] [NeZero c] {V U A : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
    (shell : U=Valtr.extra V A) (av : A⊆V) (outer : ConvexPosition A) (non : A.Nonempty)
    (minimal : ∀Z⊆V,Z.card=A.card → ConvexPosition Z →
      (Valtr.extra V A).card≤(Valtr.extra V Z).card) (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H)
    (i : Fin b) {p q : Pt} (first : fanApex V U B d i=some p)
    (second : fanApex V U B d (successor i)=some q) (two : (outerSector V A U B d i).card=2)
    (dis : Disjoint (outerSector V A U B d i) (outerSector V A U B d (successor i)))
    (next : (outerSector V A U B d (successor i)).Nonempty) :
    p∈convexHull ℝ ({B i,B (successor i),q}:Set Pt) := by
  have pq : p≠q := fun e => (successor_ne (le_trans (by decide : 2≤3) h.bs) i).symm
    (distinct_fan_apexes h.gp h.island h.bi h.bt h.bs h.dc first (e.symm ▸ second))
  apply h.first_end_with_apexes shell av outer non minimal noHex i (fanApex_spec first) (fanApex_spec second) pq
  · simpa only [outerSector,first] using two
  · simpa only [outerSector,first,second] using dis
  · simpa only [outerSector,second] using next

end
end ConvexHoles.Hexagon.LayeredFan
