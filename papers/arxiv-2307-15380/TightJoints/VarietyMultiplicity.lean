import TightJoints.Varieties.Joints
import TightJoints.SetTheory.BlowupRatio
import TightJoints.PackingMultiplicity
import TightJoints.MultiplicityConstants

namespace TightJoints.Varieties
open SetTheory Multiplicity Curves Finset
open scoped Classical
noncomputable section
variable {K L : Type*} [Field K] [Fintype L] {r d : ℕ}

/-- The marked varieties of each color form one edge at p precisely when
their tangent spaces span the ambient space with the prescribed dimensions. -/
def edgesAt (W : L→Variety K d) (color : L→Fin r) (m : Fin r→ℕ) (p : Point d K) :
    Finset (Finset L) :=
  univ.filter fun e => IsJoint W p e ∧ ∀ i,(e.filter (fun l => color l=i)).card=m i

theorem mem_edgesAt (W : L→Variety K d) (color : L→Fin r) (m : Fin r→ℕ) (p : Point d K) (e : Finset L) :
    e∈edgesAt W color m p ↔ IsJoint W p e ∧ ∀ i,(e.filter (fun l => color l=i)).card=m i := by
  simp [edgesAt]

theorem edge_arity (W : L→Variety K d) (color : L→Fin r) (m : Fin r→ℕ) (p : Point d K)
    (e : edgesAt W color m p) : e.val.card=order m := by
  have counts := ((mem_edgesAt W color m p e.val).mp e.property).2
  simpa only [counts,order] using card_eq_sum_card_fiberwise
    (s:=e.val) (t:=univ) (f:=color) (fun _ _ => mem_univ _)

def degreeSum (W : L→Variety K d) (color : L→Fin r) (i : Fin r) : ℕ :=
  ∑ l∈univ.filter (fun l => color l=i),(W l).degree

/-- A bound on every finite selection of distinct joints, with the full
hypergraph of transverse choices at each selected point. -/
def MultiplicityAdmissible (k m : Fin r→ℕ) (entropy : Bool) (C : ℝ) : Prop :=
  0≤C ∧ ∀ (K P L : Type) [Field K] [Fintype P] [Fintype L]
    (point : P→Point (dimension k m) K), Function.Injective point →
    ∀ (W : L→Variety K (dimension k m)) (color : L→Fin r), (∀ l,(W l).dim=k (color l)) →
    ∀ (live : ∀ p,Nonempty (edgesAt W color m (point p))),
      (∑ p, jointWeight (order m) (if entropy then
        @entropyMultiplicity L _ (edgesAt W color m (point p)) (live p) (order m)
        else (packingNumber (edgesAt W color m (point p)):ℝ))) ≤
      C * (∏ i,(degreeSum W color i:ℝ)^(m i))^(((order m:ℝ)-1)⁻¹)

theorem packing_of_entropy {k m : Fin r→ℕ} {C : ℝ} (large : 1<order m)
    (entropy : MultiplicityAdmissible k m true C) : MultiplicityAdmissible k m false C := by
  refine ⟨entropy.1,?_⟩
  intro K P L _ _ _ point inj W color dim live
  have bound := entropy.2 K P L point inj W color dim live
  apply le_trans _ bound
  apply sum_le_sum
  intro p _
  letI := live p
  change jointWeight (order m) _ ≤ jointWeight (order m) _
  apply Real.rpow_le_rpow (Nat.cast_nonneg _)
  · exact packing_le_entropyMultiplicity _ _ (by omega) (edge_arity W color m (point p))
  · have h : (1:ℝ)<order m := by exact_mod_cast large
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.le)

end
end TightJoints.Varieties
