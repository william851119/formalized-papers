import ColorfulKK.DegreeLaws
import ColorfulKK.DistinctPairModel

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Nonempty I] [Fintype V] [DecidableEq V] {r : ℕ}

theorem tag_mass (H : Graph I r) (hr : 3 ≤ r) (size : Fintype.card I = (r-1)^2) (i : I) (c : Fin r) :
    (push (edgeIndices (I:=I)) (indexTag H)).mass (i,some c) =
      ((H.neighbors i c).card:ℝ) / ((Fintype.card I:ℝ)*(r*(r-2):ℕ)) := by
  have card : Fintype.card I-1=r*(r-2) := by
    obtain ⟨q,e⟩ := Nat.exists_eq_add_of_le hr
    subst r
    rw [size,show 3+q-1=q+2 by omega,show 3+q-2=q+1 by omega]
    have id : (q+2)^2=(3+q)*(q+1)+1 := by ring
    omega
  have count : 2 ≤ Fintype.card I := by
    rw [size]
    have : 2 ≤ r-1 := by omega
    nlinarith
  let w := (Fintype.card I:ℝ)⁻¹ * ((r*(r-2):ℕ):ℝ)⁻¹
  rw [push_mass,Fintype.sum_prod_type,sum_eq_single i]
  · calc
      _ = ∑ j, if H.color i j=some c then w else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases ji : j=i
        · subst j; simp [indexTag,H.loopless]
        · simp [indexTag,edgeIndices_mass count,ji,card,w]
      _ = _ := by
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        simp only [Graph.neighbors,w,div_eq_mul_inv,mul_inv_rev]
        ring
  · intro a _ ai
    simp [indexTag,ai]
  · simp

theorem lemma6_33 (G : Graph V r) (P : Law (G.Sample 3)) (H : Graph I r) (A : I → Law V)
    (hr : 3 ≤ r) (sym : G.Symmetric P) (size : Fintype.card I=(r-1)^2)
    (disj : Pairwise (fun i j => Disjoint (support (A i)) (support (A j))))
    {D : ℝ} (tag : tv (push P (Triangle.colorView G)) (modelColor H A) ≤ D)
    (single : tv (push P (G.vertex 0)) (modelSingle A) ≤ D)
    (small : 2*D + sqrt ((4*((r:ℝ)-1)*Triangle.slack G P)/2) <
      1 / ((Fintype.card I:ℝ) * (r*(r-2):ℕ))) : ∀ i c, (H.neighbors i c).card=r-2 := by
  apply lemma6_33_of_index_laws H hr size _ _ (tag_mass H hr size) _ ((tag_model_close G P hr sym H A disj tag single).trans_lt small)
  intro i c
  have hit : some c ∈ colorSet r := mem_image.mpr ⟨c,mem_univ _,rfl⟩
  simp [indexLaw,uniformColor,joint,hit,colorSet_card,mul_comm]

end
end ColorfulKK.Stability
