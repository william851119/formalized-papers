import TightJoints.CountingMultiplicity
import TightJoints.VarietyMultiplicity

namespace TightJoints.Varieties
open SetTheory Curves Multiplicity Finset Real
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {r : ℕ}

/-- Cost of passing from the entropy multiplicity to the number of
unordered joint-forming choices in Theorem 1.5(b). -/
def choiceFactor (m : Fin r→ℕ) : ℝ := ∏ i,(m i:ℝ)^(m i)/(m i).factorial

theorem choiceFactor_pos (m : Fin r→ℕ) (mp : ∀i,0<m i) : 0<choiceFactor m :=
  prod_pos (fun i _ => div_pos (pow_pos (Nat.cast_pos.mpr (mp i)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))

omit [Fintype L] in
theorem packingNumber_one_le (G : Finset (Finset L)) [Nonempty G] : 1≤packingNumber G := by
  let e := Classical.arbitrary G
  have mem : {e}∈packings G := by simp [packings]
  simpa only [packingNumber,card_singleton] using le_sup (f:=card) mem

theorem edge_count_weight (G : Finset (Finset L)) [Nonempty G] (color : L→Fin r) (m : Fin r→ℕ)
    (large : 1<order m) (mp : ∀i,0<m i) (counts : ∀e i,(block G color e i).card=m i) :
    (G.card:ℝ)^(((order m:ℝ)-1)⁻¹) ≤ choiceFactor m^(((order m:ℝ)-1)⁻¹)*
      jointWeight (order m) (entropyMultiplicity G (order m)) := by
  let s := order m
  have hs : (1:ℝ)<s := by exact_mod_cast large
  have pos := choiceFactor_pos m mp
  have comp := count_le_entropyMultiplicity G color m s (by omega) mp counts
  have fac : (∏i,((m i).factorial:ℝ)/(m i:ℝ)^(m i))=(choiceFactor m)⁻¹ := by
    simp [choiceFactor]
  rw [fac,←div_eq_mul_inv] at comp
  have low := rpow_le_rpow (rpow_nonneg (div_nonneg (Nat.cast_nonneg _) pos.le) _) comp
    (div_nonneg (by positivity : 0≤(s:ℝ)) (sub_pos.mpr hs).le)
  rw [←rpow_mul (div_nonneg (Nat.cast_nonneg _) pos.le),
    show (s:ℝ)⁻¹*((s:ℝ)/(s-1))=((s:ℝ)-1)⁻¹ by field_simp [show (s:ℝ)≠0 by linarith],
    div_rpow (Nat.cast_nonneg _) pos.le,div_le_iff₀ (rpow_pos_of_pos pos _)] at low
  simpa only [s,jointWeight,mul_comm] using low

def ChoiceAdmissible (k m : Fin r→ℕ) (C : ℝ) : Prop :=
  0≤C ∧ ∀ (K P L : Type) [Field K] [Fintype P] [Fintype L]
    (point : P→Point (dimension k m) K), Function.Injective point →
    ∀ (W : L→Variety K (dimension k m)) (color : L→Fin r), (∀ l,(W l).dim=k (color l)) →
    (∀ p,Nonempty (edgesAt W color m (point p))) →
      (∑p,((edgesAt W color m (point p)).card:ℝ)^(((order m:ℝ)-1)⁻¹)) ≤
      C*(∏ i,(degreeSum W color i:ℝ)^(m i))^(((order m:ℝ)-1)⁻¹)

theorem choices_of_entropy {k m : Fin r→ℕ} {C : ℝ} (large : 1<order m) (mp : ∀i,0<m i)
    (bound : MultiplicityAdmissible k m true C) :
    ChoiceAdmissible k m (choiceFactor m^(((order m:ℝ)-1)⁻¹)*C) := by
  have factor := (rpow_pos_of_pos (choiceFactor_pos m mp) (((order m:ℝ)-1)⁻¹)).le
  refine ⟨mul_nonneg factor bound.1,?_⟩
  intro K P L _ _ _ point inj W color dims live
  have upper := bound.2 K P L point inj W color dims live
  simp only [if_true] at upper
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left upper factor)
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  letI := live p
  apply edge_count_weight _ color m large mp
  intro e i
  have count := ((mem_edgesAt ..).mp e.property).2 i
  convert count using 2
  ext l
  simp [block]

/-- The unweighted joint count in Theorem 1.5(a), before clearing its root. -/
def SimpleAdmissible (k m : Fin r→ℕ) (C : ℝ) : Prop :=
  0≤C ∧ ∀ (K P L : Type) [Field K] [Fintype P] [Fintype L]
    (point : P→Point (dimension k m) K), Function.Injective point →
    ∀ (W : L→Variety K (dimension k m)) (color : L→Fin r), (∀l,(W l).dim=k (color l)) →
    (∀p,Nonempty (edgesAt W color m (point p))) →
      (Fintype.card P:ℝ)≤C*(∏i,(degreeSum W color i:ℝ)^(m i))^(((order m:ℝ)-1)⁻¹)

theorem simple_of_packing {k m : Fin r→ℕ} {C : ℝ} (large : 1<order m)
    (bound : MultiplicityAdmissible k m false C) : SimpleAdmissible k m C := by
  refine ⟨bound.1,?_⟩
  intro K P L _ _ _ point inj W color dims live
  have upper := bound.2 K P L point inj W color dims live
  simp only [Bool.false_eq_true,if_false] at upper
  refine le_trans ?_ upper
  calc (Fintype.card P:ℝ) = ∑ _ : P,(1:ℝ) := by simp
       _ ≤ _ := by
         apply sum_le_sum
         intro p _
         letI := live p
         have hs : (1:ℝ)<order m := by exact_mod_cast large
         exact one_le_rpow (Nat.one_le_cast.mpr (packingNumber_one_le _))
           (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hs.le))

end
end TightJoints.Varieties
