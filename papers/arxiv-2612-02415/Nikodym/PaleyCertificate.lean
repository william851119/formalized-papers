import Nikodym.PaleyChains
import Mathlib.Data.Fin.VecNotation

/-! Explicit finite certificates for a square-difference-free exponent above three quarters.
The prime/digit pairs are the ten chains in Krachun, arXiv:2608.01325, §2.
All finite modular comparisons and the final integer inequality are kernel computations. -/

namespace Nikodym.SquareFreeConstruction

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chain3 : Fin 2 → Fin 3 := ![0,1]

private theorem oriented3 : IsPaleyChain chain3 := by
  unfold IsPaleyChain
  decide

private def block3 := (chainBlock (by decide : Nat.Prime 3) chain3 oriented3).power 24

private def chain11 : Fin 4 → Fin 11 := ![0,3,1,4]

private theorem oriented11 : IsPaleyChain chain11 := by
  unfold IsPaleyChain
  decide

private def block11 := (chainBlock (by decide : Nat.Prime 11) chain11 oriented11).power 12

private def chain31 : Fin 7 → Fin 31 := ![0,25,14,1,19,8,2]

private theorem oriented31 : IsPaleyChain chain31 := by
  unfold IsPaleyChain
  decide

private def block31 := (chainBlock (by decide : Nat.Prime 31) chain31 oriented31).power 8

private def chain7 : Fin 3 → Fin 7 := ![0,4,1]

private theorem oriented7 : IsPaleyChain chain7 := by
  unfold IsPaleyChain
  decide

private def block7 := (chainBlock (by decide : Nat.Prime 7) chain7 oriented7).power 15

private def chain19 : Fin 5 → Fin 19 := ![0,5,11,9,16]

private theorem oriented19 : IsPaleyChain chain19 := by
  unfold IsPaleyChain
  decide

private def block19 := (chainBlock (by decide : Nat.Prime 19) chain19 oriented19).power 10

private def chain59 : Fin 9 → Fin 59 := ![0,49,15,7,16,19,35,36,5]

private theorem oriented59 : IsPaleyChain chain59 := by
  unfold IsPaleyChain
  decide

private def block59 := (chainBlock (by decide : Nat.Prime 59) chain59 oriented59).power 7

private def chain103 : Fin 11 → Fin 103 := ![0,79,25,58,55,81,4,1,34,83,59]

private theorem oriented103 : IsPaleyChain chain103 := by
  unfold IsPaleyChain
  decide

private def block103 := (chainBlock (by decide : Nat.Prime 103) chain103 oriented103).power 6

private def chain43 : Fin 7 → Fin 43 := ![0,31,9,23,4,40,1]

private theorem oriented43 : IsPaleyChain chain43 := by
  unfold IsPaleyChain
  decide

private def block43 := (chainBlock (by decide : Nat.Prime 43) chain43 oriented43).power 8

private def chain71 : Fin 9 → Fin 71 := ![0,8,12,18,48,27,1,37,20]

private theorem oriented71 : IsPaleyChain chain71 := by
  unfold IsPaleyChain
  decide

private def block71 := (chainBlock (by decide : Nat.Prime 71) chain71 oriented71).power 7

private def chain23 : Fin 5 → Fin 23 := ![0,18,1,3,4]

private theorem oriented23 : IsPaleyChain chain23 := by
  unfold IsPaleyChain
  decide

private def block23 := (chainBlock (by decide : Nat.Prime 23) chain23 oriented23).power 10

/-- One fixed finite block suffices. The strict integer gap leaves room for rounding
an arbitrary interval length down to a power of the block's enlarged modulus. -/
theorem certified_block : ∃ q H c : ℕ, Nonempty (RankedBlock q H (Fin c)) ∧
    1 < q^2*H ∧ (q^2*H)^3 < c^4 := by
  let A := block3.glueFin block11 (by decide)
  let B := A.glueFin block31 (by decide)
  let C := B.glueFin block7 (by decide)
  let D := C.glueFin block19 (by decide)
  let E := D.glueFin block59 (by decide)
  let F := E.glueFin block103 (by decide)
  let G := F.glueFin block43 (by decide)
  let H := G.glueFin block71 (by decide)
  let I := H.glueFin block23 (by decide)
  exact ⟨_,_,_,⟨I⟩,by decide,by decide⟩

end Nikodym.SquareFreeConstruction
