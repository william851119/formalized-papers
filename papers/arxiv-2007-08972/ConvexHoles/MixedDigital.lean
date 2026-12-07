import ConvexHoles.DigitalSystem

namespace ConvexHoles
open Finset
noncomputable section

variable {s : ℕ} {κ : Fin s → Type*} [∀ i, Field (κ i)] [∀ i, Algebra BitField (κ i)]
variable (e : Fin s → ℕ) (he : ∀ i, 0 < e i)
variable (b : ∀ i, κ i ≃ₗ[BitField] (Fin (e i) → BitField))

/-- Expand each residue coefficient into its ordered block of binary coordinates. -/
def residueBits (f : ℕ → (i : Fin s) → PowerSeries (κ i)) (j : ℕ) (i : Fin s) : FormalBits :=
  PowerSeries.mk fun h => b i ((f j i).coeff (h / e i)) ⟨h % e i, Nat.mod_lt _ (he i)⟩

abbrev ResidueJets (κ : Fin s → Type*) (a : Fin s → ℕ) := (i : Fin s) → Fin (a i) → κ i

def residueRows (f : ℕ → (i : Fin s) → PowerSeries (κ i)) (a : Fin s → ℕ) (j : ℕ) :
    ResidueJets κ a := fun i r => (f j i).coeff r.val

/-- The number of whole residue coefficients needed to read the first k bits. -/
def residueDepth (k e : ℕ) := if k = 0 then 0 else (k-1)/e+1

private theorem depth_bounds (k : ℕ) {v : ℕ} (hv : 0 < v) :
    k ≤ residueDepth k v * v ∧ residueDepth k v * v ≤ k + (v-1) := by
  rcases k with _ | k
  · simp [residueDepth]
  · have rem := Nat.mod_lt k hv
    have div := Nat.mod_add_div k v
    simp only [residueDepth, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.add_mul, one_mul]
    rw [Nat.mul_comm (k/v) v]
    omega

private def flattenJets (k : Fin s → ℕ) :
    ResidueJets κ (fun i => residueDepth (k i) (e i)) →ₗ[BitField] JetProduct k :=
  LinearMap.pi fun i => (jetCoefficients (k i)).symm.toLinearMap.comp ({
    toFun := fun x h => b i (x i ⟨h.val/e i, (Nat.div_lt_iff_lt_mul (he i)).2
      (h.isLt.trans_le (depth_bounds (k i) (he i)).1)⟩) ⟨h.val % e i, Nat.mod_lt _ (he i)⟩
    map_add' := by intro x y; funext h; simp
    map_smul' := by intro c x; funext h; simp } :
      ResidueJets κ (fun l => residueDepth (k l) (e l)) →ₗ[BitField] (Fin (k i) → BitField))

private theorem flatten_surjective (k : Fin s → ℕ) : Function.Surjective (flattenJets e he b k) := by
  intro y
  refine ⟨fun i u => (b i).symm (fun r => if h : e i * u.val + r.val < k i then
    jetCoefficients (k i) (y i) ⟨_,h⟩ else 0),?_⟩
  funext i
  apply (jetCoefficients (k i)).injective
  funext h
  simp [flattenJets, Nat.div_add_mod]

private theorem flatten_rows (f : ℕ → (i : Fin s) → PowerSeries (κ i)) (k : Fin s → ℕ) (j : ℕ) :
    flattenJets e he b k (residueRows f (fun i => residueDepth (k i) (e i)) j) =
      jetRows (residueBits e he b f) k j := by
  funext i
  apply (jetCoefficients (k i)).injective
  funext h
  simp [flattenJets, residueRows, jetRows, jetCoefficients_apply, residueBits]

private theorem packed_lt (m : ℕ) {v : ℕ} (u : Fin (m / v)) (r : Fin v) :
    v * u.val + r.val < m := by
  have next := Nat.mul_le_mul_left v (Nat.succ_le_of_lt u.isLt)
  rw [Nat.mul_succ] at next
  have bound := Nat.div_mul_le_self m v
  rw [Nat.mul_comm] at bound
  have hr := r.isLt
  omega

private def readResidues (m : ℕ) :
    JetProduct (fun _ : Fin s => m) →ₗ[BitField] ResidueJets κ (fun i => m/e i) :=
  LinearMap.pi fun i => LinearMap.pi fun u => (b i).symm.toLinearMap.comp
    (LinearMap.pi fun r => (LinearMap.proj (⟨_,packed_lt m u r⟩ : Fin m)).comp
      ((jetCoefficients m).toLinearMap.comp (LinearMap.proj i)))

private theorem read_rows (f : ℕ → (i : Fin s) → PowerSeries (κ i)) (m j : ℕ) :
    readResidues e b m (jetRows (residueBits e he b f) (fun _ => m) j) =
      residueRows f (fun i => m/e i) j := by
  funext i u
  apply (b i).injective
  funext r
  simp [readResidues, jetRows, jetCoefficients_apply, residueBits, residueRows,
    Nat.mul_add_div (he i), Nat.div_eq_of_lt r.isLt, Nat.mod_eq_of_lt r.isLt]

/-- Native full-row rank at every affordable residue jet and separation by whole
residue coefficients imply an exact binary sequence. The conversion costs at most
the sum of the residue degrees minus one per place in the quality parameter. -/
theorem mixed_digital_sequence (f : ℕ → (i : Fin s) → PowerSeries (κ i)) {g t : ℕ}
    (quality : g + ∑ i, (e i - 1) ≤ t)
    (spans : ∀ m, t < m → ∀ a : Fin s → ℕ, (∑ i, a i * e i) ≤ m-g →
      Submodule.span BitField (residueRows f a '' Set.Iio m) = ⊤)
    (indep : ∀ m, t < m → LinearIndependent BitField
      (fun j : Fin m => residueRows f (fun i => m/e i) j.val)) :
    ExactSequence (digitalExpansion (residueBits e he b f)) t := by
  apply digital_system_sequence
  · intro m hm k hk
    let a := fun i => residueDepth (k i) (e i)
    let L := flattenJets e he b k
    have budget : (∑ i, a i * e i) ≤ m-g := by
      have B := sum_le_sum (s := (univ : Finset (Fin s)))
        (fun i _ => (depth_bounds (k i) (he i)).2)
      rw [sum_add_distrib,hk] at B
      dsimp [a]
      omega
    have image : L '' (residueRows f a '' Set.Iio m) =
        jetRows (residueBits e he b f) k '' Set.Iio m := by
      rw [Set.image_image]
      exact congrArg (fun v : ℕ → JetProduct k => v '' Set.Iio m)
        (funext (flatten_rows e he b f k))
    rw [←image,←Submodule.map_span,spans m hm a budget,Submodule.map_top,
      LinearMap.range_eq_top.mpr (flatten_surjective e he b k)]
  · intro m hm
    apply LinearIndependent.of_comp (readResidues e b m)
    simpa only [Function.comp_def, read_rows] using indep m hm

end
end ConvexHoles
