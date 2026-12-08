import BoxDichotomy.RestrictedGeometry
import BoxDichotomy.SizeSplit
import BoxDichotomy.DiagonalPlanar
import BoxDichotomy.BoxHelly

namespace BoxDichotomy
open Finset Diagonal RestrictedProof
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P] {V : P→Type*} [∀i,Fintype (V i)]

/-- Proposition 4.1. Partition the normalized intersection grid along its parallel
diagonals, then sum the planar segment bounds over the lower boundary. -/
theorem proposition4_1 {B : Family P V} {t : ℕ} (hd : 2≤Fintype.card P)
    (ht : 2≤t) (last : P) (rest : Restricted B last) (free : Free B t) :
    edgeCount B ≤ 27*g t (fun i=>Fintype.card (V i)) := by
  letI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp hd
  obtain ⟨j,ne⟩ := exists_ne last
  letI : Nonempty (Other last) := ⟨⟨j,ne⟩⟩
  let A := axes B last rest
  have avoid : A.FreeAxes t := restricted_free B last rest free
  have estimate := A.sum_slice_bound (A.slice_bound (by omega : 0<t) avoid)
  rw [restricted_count B last rest]
  apply estimate.trans_eq
  change 27*t*(_+_) = 27*(t*(∑i,∏j∈univ.erase i,Fintype.card (V j)))
  rw [size_split last (fun i=>Fintype.card (V i)),Nat.mul_assoc]
  congr!
/-- The extremal count of restricted families with a specified last part. -/
def restrictedZ (n : P→ℕ) (last : P) (t : ℕ) :=
  sSup {k : ℕ | ∃ B : Family P (fun i=>Fin (n i)), Restricted B last ∧ Free B t ∧ edgeCount B=k}

theorem restricted_extremum {t : ℕ} (hd : 2≤Fintype.card P) (ht : 2≤t) (n : P→ℕ) (last : P) :
    restrictedZ n last t ≤ 27*g t n := by
  apply csSup_le'
  rintro k ⟨B,rest,free,rfl⟩
  simpa only [Fintype.card_fin] using proposition4_1 hd ht last rest free
end
end BoxDichotomy
