import TightJoints.SetTheory.Blowup

namespace TightJoints.SetTheory
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {r : ℕ} {k m : Fin r→ℕ}

def order (m : Fin r→ℕ) := ∑ i,m i

def faceProduct (m : Fin r→ℕ) (F : Fin r→Finset (Finset V)) : ℝ :=
  ∏ i,((F i).card:ℝ)^(m i)

def jointRatio (m : Fin r→ℕ) (J : Finset (Finset V)) (F : Fin r→Finset (Finset V)) : ℝ :=
  (J.card:ℝ)/(faceProduct m F)^(((order m-1:ℕ):ℝ)⁻¹)

theorem sum_face_degrees (small : ∀i,k i≤dimension k m) (mult : 0<order m) :
    (∑ i,(dimension k m-k i)*m i)=dimension k m*(order m-1) := by
  have eq := calc
    (∑ i,(dimension k m-k i)*m i) + dimension k m =
      ∑ i,((dimension k m-k i)*m i + k i*m i) := by
        rw [sum_add_distrib]; rfl
    _ = ∑ i,dimension k m*m i := by simp only [←Nat.add_mul,Nat.sub_add_cancel (small _)]
    _ = dimension k m * order m := (mul_sum ..).symm
  rw [show order m=(order m-1)+1 by omega,Nat.mul_add,Nat.mul_one] at eq
  exact Nat.add_right_cancel eq

theorem blowup_ratio {J : Finset (Finset V)} {F : Fin r→Finset (Finset V)}
    (sys : JointSystem k m 0 J F) (hs : 2≤order m) (small : ∀i,k i≤dimension k m)
    {n : ℕ} (hn : 0<n) :
    jointRatio m (blowup n J) (fun i => blowup n (F i))=jointRatio m J F := by
  let d := dimension k m
  let e := order m-1
  have eu : e≠0 := by dsimp [e]; omega
  have positive : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have sc : (blowup n J).card=J.card*n^d := blowup_card J (fun P h => by simpa [d] using (sys.2 P h).1)
  have fc (i) : (blowup n (F i)).card=(F i).card*n^(d-k i) :=
    blowup_card (F i) (fun S h => by simpa [d] using sys.1 i S h)
  have fp : faceProduct m (fun i => blowup n (F i)) = faceProduct m F*((n:ℝ)^d)^e := by
    simp only [faceProduct,fc,Nat.cast_mul,Nat.cast_pow,mul_pow,prod_mul_distrib,←pow_mul,prod_pow_eq_pow_sum]
    rw [show (∑ i,(d-k i)*m i)=d*e from sum_face_degrees small (by omega)]
  unfold jointRatio
  change _ / _^((e:ℝ)⁻¹)=_ / _^((e:ℝ)⁻¹)
  have nn : 0≤faceProduct m F := prod_nonneg (fun _ _ => by positivity)
  rw [sc,fp,Nat.cast_mul,Nat.cast_pow,Real.mul_rpow nn (by positivity),
    Real.pow_rpow_inv_natCast (by positivity) eu]
  exact mul_div_mul_right _ _ (pow_ne_zero _ positive.ne')

/-- An admissible constant for unprojected joint set systems, as in §7.
The powered form includes families with a zero factor. -/
def Admissible (k m : Fin r→ℕ) (C : ℝ) : Prop :=
  0≤C ∧ ∀ (V : Type) [DecidableEq V] (J : Finset (Finset V)) (F : Fin r→Finset (Finset V)),
    JointSystem k m 0 J F → (J.card:ℝ)^(order m-1) ≤ C^(order m-1)*faceProduct m F

theorem admissible_iff {C : ℝ} (hs : 2≤order m) : Admissible k m C ↔
    0≤C ∧ ∀ (V : Type) [DecidableEq V] (J : Finset (Finset V)) (F : Fin r→Finset (Finset V)),
    JointSystem k m 0 J F → (J.card:ℝ) ≤ C*(faceProduct m F)^(((order m-1:ℕ):ℝ)⁻¹) := by
  have e : order m-1≠0 := by omega
  constructor <;> rintro ⟨nn,bound⟩ <;> refine ⟨nn,fun V _ J F sys => ?_⟩
  · have fp : 0≤faceProduct m F := prod_nonneg (fun _ _ => by positivity)
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (mul_nonneg nn (Real.rpow_nonneg fp _)) e).mp
    rw [mul_pow,Real.rpow_inv_natCast_pow fp e]
    exact bound V J F sys
  · have fp : 0≤faceProduct m F := prod_nonneg (fun _ _ => by positivity)
    simpa only [mul_pow,Real.rpow_inv_natCast_pow fp e] using
      pow_le_pow_left₀ (Nat.cast_nonneg _) (bound V J F sys) (order m-1)

end
end TightJoints.SetTheory
