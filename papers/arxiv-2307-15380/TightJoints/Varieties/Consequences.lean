import TightJoints.Varieties.CountingConsequences
import TightJoints.GeometryBound
import TightJoints.SetTheory.ConstructionsConstants

namespace TightJoints.Varieties
open SetTheory Curves Multiplicity Finset Real
open scoped Classical
noncomputable section
variable {r : ℕ} {k m : Fin r→ℕ}

/-- Theorem 1.5(a), counting every distinct joint once. -/
theorem theorem1_5a (large : 1<order m) (kp : ∀i,0<k i) (mp : ∀i,0<m i) :
    SimpleAdmissible k m (sharpConstant (dimension k m) (order m) k m) :=
  simple_of_packing large (theorem6_3 large kp mp).1

/-- Theorem 1.5(b), counting unordered choices of the varieties which
form a joint at each point. -/
theorem theorem1_5b (large : 1<order m) (kp : ∀i,0<k i) (mp : ∀i,0<m i) :
    ChoiceAdmissible k m (choiceFactor m^(((order m:ℝ)-1)⁻¹)*
      sharpConstant (dimension k m) (order m) k m) :=
  choices_of_entropy large mp (theorem1_6 large kp mp).1

/-- The same simple count in the power normalization used in Section 7. -/
theorem geometric_unweighted (large : 1<order m) (kp : ∀i,0<k i) (mp : ∀i,0<m i) :
    GeometricAdmissible k m (sharpConstant (dimension k m) (order m) k m) := by
  have bound := theorem1_5a large kp mp
  refine ⟨bound.1,?_⟩
  intro K _ P L _ _ point inj W color dims marks joint nums
  have live (p : P) : Nonempty (edgesAt W color m (point p)) :=
    ⟨⟨marks p,(mem_edgesAt ..).mpr ⟨joint p,nums p⟩⟩⟩
  have h := bound.2 K P L point inj W color dims live
  let t := order m-1
  let A := ∏i,(degreeSum W color i:ℝ)^(m i)
  have root : (order m:ℝ)-1=(t:ℝ) := by simp [t,Nat.cast_sub (show 1≤order m by omega)]
  rw [root] at h
  have power := pow_le_pow_left₀ (Nat.cast_nonneg _) h t
  rw [mul_pow,Real.rpow_inv_natCast_pow (show 0≤A by dsimp [A]; positivity) (by dsimp [t]; omega)] at power
  exact power

end
end TightJoints.Varieties
