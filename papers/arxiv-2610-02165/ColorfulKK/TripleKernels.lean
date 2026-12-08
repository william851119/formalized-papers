import ColorfulKK.NeighborRows

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [Fintype I] [Nonempty I] {r : ℕ}

theorem triple_mean (H : Graph I r) (A : I→Law V) (same : Bool) (f : (V×V)×V→ℝ) :
    mean (modelTriple H A same) f=mean (indexLaw I) (fun i=>mean (A i) (fun x=>mean (other i) (fun j=>
      mean (A j) (fun y=>mean (uniformOr (allowedThird H same i j)) (fun k=>mean (A k) (fun z=>f ((x,y),z))))))) := by
  simp only [modelTriple,mean_mixture,tripleIndices,edgeIndices,mean_joint,iid3,iid2]
  apply mean_congr_pos; intro i _
  let B (j : I) (x : V) := mean (A j) (fun y=>mean (uniformOr (allowedThird H same i j))
    (fun k=>mean (A k) (fun z=>f ((x,y),z))))
  calc
    _ = mean (other i) (fun j=>mean (A i) (B j)) := by
      apply mean_congr_pos; intro j _
      rw [mean_swap (uniformOr (allowedThird H same i j)) (A i)]
      apply mean_congr_pos; intro x _
      exact mean_swap ..
    _ = _ := mean_swap ..

def dropTag (z : ((V×Option (Fin r))×V)×V) := ((z.1.1.1,z.1.2),z.2)

theorem model_false (H : Graph I r) (A : I→Law V)
    (disj : ∀i j,i≠j→Disjoint (support (A i)) (support (A j))) :
    modelTriple H A false=fork (modelSingle A) (otherKernel A) (otherKernel A) := by
  apply law_ext_mean; intro f
  rw [triple_mean,fork,mean_joint,mean_joint,modelSingle,mean_mixture]
  apply mean_congr_pos; intro i _
  apply mean_congr_pos; intro x px
  have e (j : I) : allowedThird H false i j=univ.erase i := by ext k; simp [allowedThird]
  simp only [e,otherKernel,identify_hit A disj i x px,mean_mixture]
  rfl

theorem model_true (h : 2≤Fintype.card I) (H : Graph I r) (A : I→Law V)
    (disj : ∀i j,i≠j→Disjoint (support (A i)) (support (A j))) :
    modelTriple H A true=push (fork (coloredBase H A) (coloredKernel H A) (coloredKernel H A)) dropTag := by
  apply law_ext_mean; intro f
  rw [triple_mean,mean_push,fork,mean_joint,mean_joint,coloredBase,mean_mixture]
  apply mean_congr_pos; intro i _
  rw [mean_joint]
  apply mean_congr_pos; intro x px
  let val (c : Option (Fin r)) (j : I) := mean (A j) (fun y=>mean (sameNeighbor H i c)
    (fun k=>mean (A k) (fun z=>f ((x,y),z))))
  have e (j : I) : allowedThird H true i j=neighbors H i (H.color i j) := by ext k; simp [allowedThird,neighbors]
  simp only [e]
  change mean (other i) (fun j=>val (H.color i j) j)=_
  rw [mean_neighbors]
  · apply mean_congr_pos; intro c _
    simp only [coloredKernel,identify_hit A disj i x px,mean_mixture,val,dropTag,Function.comp_apply]
  · exact h

end
end ColorfulKK.Stability
