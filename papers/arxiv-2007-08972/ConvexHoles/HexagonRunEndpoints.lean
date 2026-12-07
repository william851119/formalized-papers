import ConvexHoles.HexagonFanLast
import ConvexHoles.HexagonRunPoints

namespace ConvexHoles.Hexagon.LayeredFan
open Finset
open scoped Classical Fin.NatCast
noncomputable section
variable {b c : ℕ} [NeZero b] [NeZero c] {V U A : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
include h

/-- The two nonconvex end triangles used in the chain replacement.
The four boundary vertices and four apexes are indexed in their original
cyclic lists, including runs that pass through index zero. -/
theorem run_triangles (shell : U=Valtr.extra V A) (av : A⊆V) (outer : ConvexPosition A)
    (non : A.Nonempty) (minimal : ∀Z⊆V,Z.card=A.card → ConvexPosition Z →
      (Valtr.extra V A).card≤(Valtr.extra V Z).card)
    (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H) (i : Fin b) (t : ℕ)
    (occ : ∀k<t+2,(fanApex V U B d (i+(k:Fin b))).isSome=true)
    (two : (outerSector V A U B d i).card=2)
    (dis : Disjoint (outerSector V A U B d i) (outerSector V A U B d (i+1)))
    (next : (outerSector V A U B d (i+1)).Nonempty)
    (last : (outerSector V A U B d (i+((t+1:ℕ):Fin b))).card=2)
    (endDis : Disjoint (outerSector V A U B d (i+(t:Fin b)))
      (outerSector V A U B d (i+((t+1:ℕ):Fin b))))
    (prior : (outerSector V A U B d (i+(t:Fin b))).Nonempty) :
    runApex V U B d i 0∈convexHull ℝ ({runBase B i 0,runBase B i 1,runApex V U B d i 1}:Set Pt) ∧
    runApex V U B d i (t+1)∈convexHull ℝ ({runBase B i (t+1),runBase B i (t+2),runApex V U B d i t}:Set Pt) := by
  have bs := le_trans (by decide : 2≤3) h.bs
  let J (k : ℕ) := i+(k:Fin b)
  have step (k : ℕ) : successor (J k)=J (k+1) := by simp [J,successor_add bs,add_assoc]
  have op (k : ℕ) (small : k<t+2) : fanApex V U B d (J k)=some (runApex V U B d i k) :=
    apexAt_some (occ k small)
  have zero : J 0=i := by simp [J]
  have one : J 1=i+1 := by simp [J]
  have first := h.first_end_triangle shell av outer non minimal noHex (J 0) (op 0 (by omega))
    (by rw [step]; exact op 1 (by omega)) (zero.symm ▸ two) (by rw [step,zero,one]; exact dis)
    (by rw [step,one]; exact next)
  have final := h.last_end_triangle shell av outer non minimal noHex (J t) (op t (by omega))
    (by rw [step]; exact op (t+1) (by omega)) (by rw [step]; exact last)
    (by rw [step]; exact endDis) prior
  rw [step] at first
  rw [step,step] at final
  exact ⟨first,final⟩

end
end ConvexHoles.Hexagon.LayeredFan
