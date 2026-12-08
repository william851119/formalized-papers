import ColorfulKK.PlaneRounding
import ColorfulKK.StabilityModels

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Nonempty I] [Fintype V] {r : ℕ} (H : Graph I r)

def differentThird (i j : I) : Finset I := (univ.erase i) \ allowedThird H true i j

def differentIndices := joint (edgeIndices (I:=I)) (fun ij => uniformOr (differentThird H ij.1 ij.2))

def differentTriple (A : I → Law V) := mixture (differentIndices H)
  (fun ijk => iid3 (A ijk.1.1) (A ijk.1.2) (A ijk.2))

omit [Nonempty I] in
theorem class_sizes (size : Fintype.card I = (r-1)^2) (hr : 3 ≤ r)
    (complete : H.Complete) (degrees : ∀ i c, (H.neighbors i c).card = r-2) {i j : I}
    (ij : i ≠ j) : (univ.erase i).card = r*(r-2) ∧
    (allowedThird H true i j).card = r-2 ∧ (differentThird H i j).card = (r-1)*(r-2) := by
  have full : (univ.erase i).card = r*(r-2) := by
    simp only [card_erase_of_mem (mem_univ _),card_univ,size]
    obtain ⟨q,e⟩ := Nat.exists_eq_add_of_le hr
    subst r
    simp only [show 3+q-1=q+2 by omega,show 3+q-2=q+1 by omega]
    have arith : (q+2)^2 = (3+q)*(q+1)+1 := by ring
    omega
  have same : (allowedThird H true i j).card = r-2 := by
    cases col : H.color i j with
    | none => simpa [col] using complete ij
    | some c =>
      suffices h : allowedThird H true i j = H.neighbors i c by rw [h,degrees]
      ext k
      simp only [allowedThird,Graph.neighbors,mem_filter,mem_erase,mem_univ,and_true,Bool.true_eq_false,
        false_or,true_and,col]
      constructor
      · exact And.right
      · intro e
        exact ⟨fun hk => by subst k; simp [H.loopless] at e, e⟩
  refine ⟨full,same,?_⟩
  have sub : allowedThird H true i j ⊆ univ.erase i := filter_subset _ _
  rw [differentThird,card_sdiff_of_subset sub,full,same]
  obtain ⟨q,e⟩ := Nat.exists_eq_add_of_le hr
  subst r
  simp only [show 3+q-1=q+2 by omega,show 3+q-2=q+1 by omega]
  have arith : (3+q)*(q+1)=(q+2)*(q+1)+(q+1) := by ring
  omega

theorem index_mixture (size : Fintype.card I = (r-1)^2) (hr : 3 ≤ r)
    (complete : H.Complete) (degrees : ∀ i c, (H.neighbors i c).card = r-2)
    (p : ℝ) (weight : p = ((r:ℝ)-1)/r) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    tripleIndices H false = binaryMix p p0 p1 (differentIndices H) (tripleIndices H true) := by
  have rpos : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have tpos : 0 < ((r:ℝ)-2) := by
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have upos : 0 < ((r:ℝ)-1) := by linarith
  have fullCard (i : I) : (univ.erase i).Nonempty := by
    apply card_pos.mp
    simp only [card_erase_of_mem (mem_univ _),card_univ,size]
    have e : 2 ≤ r-1 := by omega
    nlinarith [Nat.sub_add_cancel (by nlinarith : 1 ≤ (r-1)^2)]
  apply Law.ext_mass
  rintro ⟨⟨i,j⟩,k⟩
  by_cases eq : i=j
  · subst j
    have hz : (edgeIndices (I:=I)).mass (i,i) = 0 := by
      simp [edgeIndices,joint,other,uniformOr_hit _ (fullCard i)]
    simp [tripleIndices,differentIndices,binaryMix,mix,joint,hz]
  · obtain ⟨full,same,diff⟩ := class_sizes H size hr complete degrees eq
    have positive : (allowedThird H true i j).Nonempty := card_pos.mp (by rw [same]; omega)
    have more : (differentThird H i j).Nonempty := card_pos.mp (by rw [diff]; exact Nat.mul_pos (by omega) (by omega))
    have allEq : allowedThird H false i j = univ.erase i := by ext a; simp [allowedThird]
    simp only [tripleIndices,differentIndices,binaryMix,mix,joint,allEq,uniformOr_hit _ (fullCard i),
      uniformOr_hit _ positive,uniformOr_hit _ more,uniform_mass,full,same,diff,Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_one,Nat.cast_ofNat]
    by_cases ki : k=i
    · subst k
      simp [differentThird,allowedThird]
    · have mem : k ∈ univ.erase i := mem_erase.mpr ⟨ki,mem_univ _⟩
      by_cases ms : k ∈ allowedThird H true i j
      · have off : k ∉ differentThird H i j := fun h => (mem_sdiff.mp h).2 ms
        simp only [mem,ms,off,if_true,if_false,mul_zero,zero_add,weight]
        field_simp
        ring
      · have on : k ∈ differentThird H i j := mem_sdiff.mpr ⟨mem,ms⟩
        simp only [mem,ms,on,if_true,if_false,mul_zero,add_zero,weight]
        field_simp

theorem differentTriple_mix (A : I → Law V) (size : Fintype.card I = (r-1)^2) (hr : 3 ≤ r)
    (complete : H.Complete) (degrees : ∀ i c, (H.neighbors i c).card = r-2)
    (p : ℝ) (weight : p = ((r:ℝ)-1)/r) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    modelTriple H A false = binaryMix p p0 p1 (differentTriple H A) (modelTriple H A true) := by
  unfold modelTriple differentTriple
  rw [index_mixture H size hr complete degrees p weight p0 p1]
  apply Law.ext_mass
  intro x
  simp only [mixture_mass,binaryMix,mix,add_mul,mul_assoc,sum_add_distrib,←mul_sum]

end
end ColorfulKK.Stability
