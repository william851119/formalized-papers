import ConvexHoles.HexagonRunEndpoints
import ConvexHoles.HexagonRunCounts
import ConvexHoles.HexagonReduction

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical Fin.NatCast
noncomputable section

/-- The geometric conclusion of Valtr's two nonconvex end cases on a
particular layered fan. All points of the replacement chain and all
sectors refer to the original configuration. -/
def RunChain {b : ℕ} [NeZero b] (V A U : Finset Pt) (B : Fin b → Pt) (d : Pt) : Prop :=
  ∀(i : Fin b) (n : ℕ),2≤n → n<b → (∀k<n,(fanApex V U B d (i+(k:Fin b))).isSome=true) →
    runApex V U B d i 0∈convexHull ℝ ({runBase B i 0,runBase B i 1,runApex V U B d i 1}:Set Pt) →
    runApex V U B d i (n-1)∈convexHull ℝ ({runBase B i (n-1),runBase B i n,runApex V U B d i (n-2)}:Set Pt) →
    ∃H : Finset Pt,H.card=n+2 ∧ H⊆V ∧ (H:Set Pt)⊆convexHull ℝ (A:Set Pt) ∧ Disjoint A H ∧
      ConvexPosition ((A \ sectorRun (outerSector V A U B d) i n)∪H)

/-- Valtr's Lemma 2 from its geometric two-end replacement. The
induction supplies the required two outer points in each end sector
and a distinct outer point in each adjacent sector. -/
theorem LayeredFan.run_bound_from_chain {b c : ℕ} [NeZero b] [NeZero c] {V U A : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
    (shell : U=Valtr.extra V A) (av : A⊆V) (outer : ConvexPosition A) (non : A.Nonempty)
    (minimal : ∀Z⊆V,Z.card=A.card → ConvexPosition Z → (Valtr.extra V A).card≤(Valtr.extra V Z).card)
    (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H) (chain : RunChain V A U B d) :
    RunBound V A U B d := by
  let S := outerSector V A U B d
  let occupied (j : Fin b) := (fanApex V U B d j).isSome=true
  have subset (j) : S j⊆A := by
    cases eq : fanApex V U B d j with
    | none => simp [S,outerSector,eq]
    | some w => simpa [S,outerSector,eq] using filter_subset (fun x => x∈threeSector (B (successor j)) w (B j)) A
  intro index length shortRun allOccupied
  have irr : (Classical.decEq Pt) = (inferInstance : DecidableEq Pt) := Subsingleton.elim _ _
  change (@sectorRun Pt (inferInstance : DecidableEq Pt) b _ S index length).card≤length+1
  rw [←irr]
  refine run_bound_from_ends S occupied av outer non minimal subset (fun j _ => h.single_bound shell av outer noHex j) ?_ index length shortRun allOccupied
  intro i t short occ two dis next last endDis prior
  have ends := h.run_triangles shell av outer non minimal noHex i t occ two dis next last endDis prior
  have answer := chain i (t+2) (by omega) short occ ends.1 (by
    simpa only [show t+2-1=t+1 by omega,show t+2-2=t by omega] using ends.2)
  let P (D : DecidableEq Pt) : Prop := by
    letI : DecidableEq Pt := D
    exact ∃H : Finset Pt, H.card=t+2+2 ∧ H⊆V ∧ (H:Set Pt)⊆convexHull ℝ (A:Set Pt) ∧ Disjoint A H ∧
      ConvexPosition ((A \ @sectorRun Pt D b _ S i (t+2))∪H)
  change P (Classical.decEq Pt)
  rw [irr]
  exact answer

end
end ConvexHoles.Hexagon
