import Kakeya.SelectedLines

namespace Spread
open MvPolynomial
open scoped Classical
noncomputable section

/-- Horizontal and total degree are both strictly bounded. -/
def testSpace (F : Type*) [Field F] (s U V : ℕ) : Submodule F (Kakeya.Poly (Fin (s+1)) F) :=
  Finsupp.supported F F {e | e.tail.degree < U ∧ e.degree < V}

theorem mem_testSpace {F : Type*} [Field F] {s U V : ℕ} {f : Kakeya.Poly (Fin (s+1)) F} :
    f ∈ testSpace F s U V ↔ ∀ e ∈ f.support, e.tail.degree < U ∧ e.degree < V := Iff.rfl

def testIndices (s U V : ℕ) : Finset (Kakeya.Exponent s × ℕ) :=
  Kakeya.indexFibers ((Kakeya.boundedExponents s U).filter fun i => i.degree < U)
    fun i => Finset.range (V-i.degree)

@[simp] theorem mem_testIndices {s U V : ℕ} (i : Kakeya.Exponent s) (j : ℕ) :
    (i,j) ∈ testIndices s U V ↔ i.degree < U ∧ j+i.degree < V := by
  simp only [testIndices,Kakeya.mem_indexFibers,Finset.mem_filter,Kakeya.mem_boundedExponents,
    Finset.mem_range]
  omega

theorem testSpace_finrank (F : Type*) [Field F] (s U V : ℕ) :
    Module.finrank F (testSpace F s U V) = (testIndices s U V).card := by
  let S : Set (Kakeya.Exponent (s+1)) := {e | e.tail.degree < U ∧ e.degree < V}
  let e : S ≃ ↥(testIndices s U V) := Kakeya.splitExponent.subtypeEquiv fun m => by
    change _ ↔ (m.tail,m 0) ∈ _
    rw [mem_testIndices]
    have deg := Kakeya.degree_cons m.tail (m 0)
    rw [Finsupp.cons_tail] at deg
    change (_ ∧ m.degree < _) ↔ _
    rw [deg]
  letI : Fintype S := Fintype.ofEquiv _ e.symm
  change Module.finrank F (Finsupp.supported F F S) = _
  rw [(Finsupp.supportedEquivFinsupp (M:=F) (R:=F) S).finrank_eq,Module.finrank_finsupp_self]
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

theorem testSpace_dimension (F : Type*) [Field F] {s U V : ℕ} (hU : 0<U) (hUV : U≤V) :
    Module.finrank F (testSpace F s U V) =
      (V-U)*(U+s-1).choose s + (U+s).choose (s+1) := by
  rw [testSpace_finrank,testIndices,Kakeya.card_indexFibers]
  have e : ((Kakeya.boundedExponents s U).filter fun i => i.degree < U) =
      Kakeya.boundedExponents s (U-1) := by ext i; simp; omega
  rw [e]
  calc
    _ = ∑ i ∈ Kakeya.boundedExponents s (U-1), ((V-U) + ((U-1)+1-i.degree)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.card_range]
      have := Kakeya.mem_boundedExponents.mp hi
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib,Kakeya.sum_simplex_fibers]
      simp [Kakeya.card_boundedExponents, show U-1+s=U+s-1 by omega,
        show U+s-1+1=U+s by omega, Nat.mul_comm]

end
end Spread
