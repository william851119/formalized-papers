import TightJoints.SourceDefinitions
import TightJoints.Curves.SparseReplacement
import TightJoints.Curves.Marked

namespace TightJoints.Curves
open Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {d : ℕ} {J : Finset (Point d K)} {B : Finset (Curve d K)}

private theorem compare_fees {a b c f n k : ℕ} (h : a≤b) (u : k*b<n*c) (v : c≤f) :
    a*k<f*n := by
  rw [Nat.mul_comm a,Nat.mul_comm f]
  exact (Nat.mul_le_mul_left k h).trans_lt (u.trans_le (Nat.mul_le_mul_left n v))

/-- Definition 5.6 implies the strict inequalities on all nonempty proper
subsets used by the balancing lemma. This step allows any choice of the
d independent tangents at each joint. -/
theorem critical_marked_cuts (C : Configuration K ↥J ↥B d)
    (pts : ∀p,C.point p=p.val) (labels : ∀l,C.curve l=l.val)
    (crit : GeometricallyCritical J B) (T : Finset ↥J) (live : T.Nonempty) (proper : T≠univ) :
    C.totalCost univ/(Fintype.card ↥J:ℝ) < C.totalCost T/(T.card:ℝ) := by
  obtain ⟨B',joints,cost⟩:=C.sparse_replacement T
  let J' := T.image Subtype.val
  have size : J'.card=T.card := card_image_of_injective _ Subtype.val_injective
  have small : T.card<J.card := by
    have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,proper⟩)
    simpa only [card_univ,Fintype.card_coe] using h
  have compare := crit J' B' (by
    rintro p hp
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hp
    simpa only [←pts u] using joints u hu) (live.image _) (size ▸ small)
  rw [size] at compare
  have full : (∑l : ↥B,C.cost l)≤∑l∈B,l.degree := by
    rw [←B.sum_coe_sort Curve.degree]
    exact sum_le_sum (fun l _=> (min_le_left (C.curve l).degree (C.curvePoints l).card).trans_eq
      (congrArg Curve.degree (labels l)))
  have strict := compare_fees full compare cost
  have fullpos : 0<(Fintype.card ↥J:ℝ) := by rw [Fintype.card_coe]; exact_mod_cast (live.card_pos.trans small)
  apply (div_lt_div_iff₀ fullpos (Nat.cast_pos.mpr live.card_pos)).mpr
  rw [C.totalCost_univ,Fintype.card_coe]
  unfold Configuration.totalCost Capped.cost Capped.fee
  exact_mod_cast strict

/-- Lemma 5.7 under the paper's global comparison with all smaller
geometric configurations. Each chosen-curve incidence is as in §2.1.
Here σ is written explicitly as the sum of the d quantities 1−β. -/
theorem lemma5_7_geometric (C : Configuration K ↥J ↥B d)
    (pts : ∀p,C.point p=p.val) (labels : ∀l,C.curve l=l.val)
    (crit : GeometricallyCritical J B) (live : J.Nonempty)
    (enough : ∀l : ↥B, l.val.degree≤(C.curvePoints l).card) :
    ∃z : ↥J→ℝ, (∀p,0<z p) ∧ ∀p,
      ∑ i, (1-C.beta z p i)=(d:ℝ)-(∑l∈B,(l.degree:ℝ))/(J.card:ℝ) := by
  letI := live.to_subtype
  obtain ⟨z,pos,mean⟩:=C.lemma5_7 (critical_marked_cuts C pts labels crit)
  have full : C.totalCost univ=∑l∈B,(l.degree:ℝ) := by
    rw [C.totalCost_univ,←B.sum_coe_sort (fun l=>(l.degree:ℝ))]
    apply sum_congr rfl
    intro l _
    simp only [Configuration.cost,labels,min_eq_left (enough l)]
  refine ⟨z,pos,fun p=>?_⟩
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mean,full,Fintype.card_coe]

/-- The finite-set formulation with the marked tangents selected directly
from the hypotheses of the lemma. -/
theorem lemma5_7 (joints : ∀p∈J,IsJoint (B : Set (Curve d K)) p)
    (crit : GeometricallyCritical J B) (live : J.Nonempty)
    (enough : ∀l : ↥B,l.val.degree≤((mark J B joints).curvePoints l).card) :
    ∃z : ↥J→ℝ, (∀p,0<z p) ∧ ∀p, ∑i,(1-(mark J B joints).beta z p i) =
      ((d:ℝ)*J.card-(∑l∈B,(l.degree:ℝ)))/(J.card:ℝ) := by
  obtain ⟨z,pos,mean⟩:=lemma5_7_geometric (mark J B joints) (fun _=>rfl) (fun _=>rfl) crit live enough
  refine ⟨z,pos,fun p=>?_⟩
  rw [mean,sub_div,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr live.card_pos.ne')]

end
end TightJoints.Curves
