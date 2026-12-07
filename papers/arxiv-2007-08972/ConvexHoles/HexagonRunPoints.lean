import ConvexHoles.HexagonRecenter

namespace ConvexHoles.Hexagon
open scoped Fin.NatCast
noncomputable section

abbrev runBase {b : ℕ} [NeZero b] (B : Fin b → Pt) (i : Fin b) (k : ℕ) :=
  B (i+(k:Fin b))

abbrev runApex {b : ℕ} [NeZero b] (V U : Finset Pt) (B : Fin b → Pt) (d : Pt) (i : Fin b) (k : ℕ) :=
  apexAt V U B d (i+(k:Fin b))

end
end ConvexHoles.Hexagon
