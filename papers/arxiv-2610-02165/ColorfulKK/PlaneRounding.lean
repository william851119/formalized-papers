import ColorfulKK.AffinePlane
import ColorfulKK.Variation

namespace ColorfulKK.Stability
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {r : ℕ} (H : Graph I r)

/-- At the scale of one ordered pair of classes the degree can be rounded
exactly. The second law assigns equal mass to all colors at each vertex. -/
theorem round_degree (N n r D : ℕ) (hN : 0 < N) (hr : 3 ≤ r)
    (num : D = r*(r-2)) (h : |(n : ℝ)/(N*D) - 1/(N*r)| < 1/(N*D)) : n = r-2 := by
  have pN : 0 < (N : ℝ) := by exact_mod_cast hN
  have pr : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have pd : 0 < ((r-2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r-2)
  have pD : 0 < (D : ℝ) := by rw [num,Nat.cast_mul]; positivity
  have den : 0 < (N : ℝ)*D := mul_pos pN pD
  have exact_value : 1 / ((N : ℝ)*r) = ((r-2 : ℕ) : ℝ)/(N*D) := by
    rw [num,Nat.cast_mul]
    field_simp
  rw [exact_value,←sub_div,abs_div, abs_of_pos den] at h
  have gap := (div_lt_div_iff_of_pos_right den).mp h
  rcases abs_lt.mp gap with ⟨lo,hi⟩
  have a : (n:ℝ) < ((r-2 : ℕ):ℝ)+1 := by linarith
  have b : ((r-2 : ℕ):ℝ) < (n:ℝ)+1 := by linarith
  have a' : n < (r-2)+1 := by exact_mod_cast a
  have b' : r-2 < n+1 := by exact_mod_cast b
  omega

theorem lemma6_33_of_index_laws (hr : 3 ≤ r) (size : Fintype.card I = (r-1)^2)
    (P Q : Law (I × Option (Fin r)))
    (pairs : ∀ i c, P.mass (i,some c) = ((H.neighbors i c).card : ℝ) /
      ((Fintype.card I : ℝ) * (r*(r-2) : ℕ)))
    (independent : ∀ i c, Q.mass (i,some c) = 1 / ((Fintype.card I : ℝ) * r))
    (close : tv P Q < 1 / ((Fintype.card I : ℝ) * (r*(r-2) : ℕ))) :
    ∀ i c, (H.neighbors i c).card = r-2 := by
  intro i c
  have cap := (tv_event_max P Q).1 {(i,some c)}
  simp only [eventMass,sum_singleton,pairs,independent] at cap
  apply round_degree (Fintype.card I) _ r (r*(r-2)) _ hr rfl (cap.trans_lt close)
  rw [size]; exact pow_pos (by omega) _

/-- The two discrete consequences of stability give exactly the hypotheses
in the finite affine-plane characterization. -/
theorem plane_of_rainbow_extensions (hr : 3 ≤ r) (size : Fintype.card I = (r-1)^2)
    (complete : H.Complete) (degree : ∀ i c, (H.neighbors i c).card = r-2)
    (wedge : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → H.color i j ≠ H.color i k → H.Rainbow i j k) :
    H.PlaneColoring := by
  apply H.lemma6_4
  refine ⟨hr,size,complete,fun i _ c _ => degree i c,?_⟩
  intro i j ij
  cases col : H.color i j with
  | none => simpa [col] using complete ij
  | some c =>
    have eq : H.extensions i j = univ \ (H.line i c) := by
      ext k
      simp only [Graph.extensions,mem_filter,mem_univ,true_and,mem_sdiff,H.mem_line,not_or]
      constructor
      · intro rb
        exact ⟨rb.2.1.symm,fun kc => rb.2.2.2.2.2.2.1 (col.trans kc.symm)⟩
      · rintro ⟨ki,kc⟩
        have jk : j ≠ k := by rintro rfl; exact kc col
        exact wedge i j k ij (Ne.symm ki) jk (fun e => kc (e.symm.trans col))
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,size,Graph.line,
      card_insert_of_notMem (H.self_off_neighbors i c),degree]
    obtain ⟨q,e⟩ := Nat.exists_eq_add_of_le hr
    subst r
    simp only [show 3+q-1=q+2 by omega,show 3+q-2=q+1 by omega]
    have arith : (q+2)^2=(q+2)*(q+1)+(q+1+1) := by ring
    omega

end
end ColorfulKK.Stability
