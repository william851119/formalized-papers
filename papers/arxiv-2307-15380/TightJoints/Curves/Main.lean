import TightJoints.Curves.CriticalRestriction
import TightJoints.Curves.Degree
import TightJoints.Curves.Marked

namespace TightJoints.Curves
open Finset CliquePowers KKEntropy.Joints
noncomputable section
variable {d : ℕ} {K P L : Type*} [Field K]

/-- Theorem 1.4 for the marked configurations used in the proof. -/
theorem sharp_curves [Fintype P] [Fintype L] (C : TightJoints.Curves.Configuration K P L d)
    (hd : 0<d) {x : ℝ} (hx : (d:ℝ)≤x) (size : (Fintype.card P:ℝ)=realChoose x d) :
    realChoose x (d-1) ≤ (∑ l, (C.curve l).degree : ℕ) := by
  classical
  have hp : 0<Fintype.card P := Nat.cast_pos.mp (size ▸ realChoose_positive (by linarith))
  haveI : Nonempty P := Fintype.card_pos_iff.mp hp
  obtain ⟨S,ne,ep,rate,z,hz,mean_eq⟩ := C.balanced_restriction hd
  haveI : Nonempty S := ne.to_subtype
  let l := C.pick (Classical.arbitrary P) ⟨0,hd⟩
  have pos := (C.curve l).positive.trans_le
    (single_le_sum (fun j _ => Nat.zero_le ((C.curve j).degree)) (mem_univ l))
  apply lift_line_bound hd ne.card_pos ep (card_le_univ _) pos hx size rate
  intro y hy hcard
  apply (C.induced S).balanced_degree_bound hd _ ep z hz mean_eq hy
  simpa using hcard

/-- Theorem 1.4. For an arbitrary field, a finite family of irreducible
affine curves which forms binomial(x,d) joints has total degree at least
binomial(x,d−1). Regular points and independent tangents are part of IsJoint. -/
theorem theorem1_4 (J : Finset (Point d K)) (B : Finset (Curve d K))
    (joints : ∀ p ∈ J, IsJoint (B : Set (Curve d K)) p) (hd : 0<d)
    {x : ℝ} (hx : (d:ℝ)≤x) (size : (J.card:ℝ)=realChoose x d) :
    realChoose x (d-1) ≤ (∑ l ∈ B,l.degree : ℕ) := by
  classical
  have h := sharp_curves (mark J B joints) hd hx (by simpa using size)
  change realChoose x (d-1) ≤ (∑ l : ↥B, l.val.degree : ℕ) at h
  simpa only [sum_coe_sort] using h

end
end TightJoints.Curves
