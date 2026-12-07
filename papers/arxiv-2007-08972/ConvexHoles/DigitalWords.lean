import ConvexHoles.DigitalBlocks
import ConvexHoles.BinaryStreams
import Mathlib.Data.Nat.Pairing

namespace ConvexHoles
open Set Finset
open scoped Classical
noncomputable section
variable {s : ℕ}

theorem streamWord_eq_iff (a b : ℕ → Bool) (k : ℕ) :
    streamWord a k=streamWord b k ↔ ∀ j<k,a j=b j := by
  induction k with
  | zero => simp [streamWord]
  | succ k ih =>
    have eqv : streamWord a (k+1)=streamWord b (k+1) ↔ streamWord a k=streamWord b k ∧ a k=b k := by
      constructor
      · intro h
        have val := congrArg Fin.val h
        change 2*(streamWord a k).val+(a k).toNat=2*(streamWord b k).val+(b k).toNat at val
        cases ha : a k <;> cases hb : b k <;> simp_all [Fin.ext_iff] <;> omega
      · rintro ⟨words,bit⟩
        apply Fin.ext
        change 2*(streamWord a k).val+(a k).toNat=2*(streamWord b k).val+(b k).toNat
        rw [words,bit]
    rw [eqv,ih]
    constructor
    · rintro ⟨earlier,last⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
      · exact earlier _ h
      · exact last
    · exact fun h => ⟨fun j hj => h j (by omega),h k (by omega)⟩

def bitOf (z : BitField) : Bool := decide (z=1)

theorem bitOf_injective : Function.Injective bitOf := by
  decide +revert

def jetWord (k : ℕ) : BitsJet k ≃ BinaryWord k := by
  let encode (v : BitsJet k) := streamWord (fun j => if h : j<k then bitOf (jetCoefficients k v ⟨j,h⟩) else false) k
  letI := Fintype.ofEquiv (Fin k → BitField) (jetCoefficients k).symm.toEquiv
  refine Equiv.ofBijective encode ((Fintype.bijective_iff_injective_and_card encode).mpr ⟨?_,?_⟩)
  · intro v w eq
    apply (jetCoefficients k).injective
    funext j
    apply bitOf_injective
    have h := (streamWord_eq_iff _ _ k).mp eq j.val j.isLt
    simpa [j.isLt] using h
  · rw [Fintype.card_congr (jetCoefficients k).toEquiv]
    simp [BinaryWord,BitField]

theorem jetWord_apply (k : ℕ) (f : FormalBits) :
    jetWord k (jet k f)=streamWord (fun j => bitOf (f.coeff j)) k := by
  apply (streamWord_eq_iff _ _ k).mpr
  intro j hj
  simp [hj,jetCoefficients_apply]

/-- A fixed digital shift. Point n has a zero in every position pair(n,r),
so its real expansion never has an eventually all-one tail. -/
def digitalShift (u : ℕ → Fin s → FormalBits) (i : Fin s) : FormalBits :=
  PowerSeries.mk fun j => -(indexSeries u (Nat.unpair j).1 i).coeff j

def shiftedBit (u : ℕ → Fin s → FormalBits) (n : ℕ) (i : Fin s) (j : ℕ) : Bool :=
  bitOf (((indexSeries u n i)+(digitalShift u i)).coeff j)

theorem shiftedBit_zero (u : ℕ → Fin s → FormalBits) (n : ℕ) (i : Fin s) (r : ℕ) :
    shiftedBit u n i (Nat.pair n r)=false := by
  simp only [shiftedBit,digitalShift,map_add,PowerSeries.coeff_mk,Nat.unpair_pair,add_neg_cancel]
  decide

theorem shiftedBit_zeros_unbounded (u : ℕ → Fin s → FormalBits) (n : ℕ) (i : Fin s) (r : ℕ) :
    ∃ j≥r,shiftedBit u n i j=false :=
  ⟨Nat.pair n r,Nat.right_le_pair ..,shiftedBit_zero u n i r⟩

def digitalExpansion (u : ℕ → Fin s → FormalBits) : BinaryExpansion s :=
  expansionOfStreams (shiftedBit u) fun n i => ⟨Nat.pair n 0,shiftedBit_zero u n i 0⟩

theorem digitalExpansion_word (u : ℕ → Fin s → FormalBits) (m n : ℕ) (i : Fin s) :
    (digitalExpansion u).word m n i=jetWord m (jet m (indexSeries u n i+digitalShift u i)) :=
  (jetWord_apply m _).symm

end
end ConvexHoles
