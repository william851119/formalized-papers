import ColorfulKK.StabilityTags

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Nonempty I] [Fintype V] {r : ℕ}
def neighbors (H : Graph I r) (i : I) (c : Option (Fin r)) := (univ.erase i).filter (fun j=>H.color i j=c)
def neighborMark (H : Graph I r) (i : I) := push (other i) (H.color i)
def sameNeighbor (H : Graph I r) (i : I) (c : Option (Fin r)) := uniformOr (neighbors H i c)

theorem neighbor_disintegration (h : 2≤Fintype.card I) (H : Graph I r) (i : I) :
    push (other i) (fun j=>(H.color i j,j))=joint (neighborMark H i) (sameNeighbor H i) := by
  let S := univ.erase i
  have ne : S.Nonempty := other_nonempty h i
  let w : ℝ := (S.card:ℝ)⁻¹
  have old (j : I) : (other i).mass j=if j∈S then w else 0 := by
    rw [other,uniformOr_hit _ ne,uniform_mass]
  have mass (c : Option (Fin r)) : (neighborMark H i).mass c=((neighbors H i c).card:ℝ)*w := by
    rw [neighborMark,push_mass]
    simp_rw [old]
    change _=(((S.filter (fun j=>H.color i j=c)).card:ℝ)*w)
    calc
      _ = ∑j∈S.filter (fun j=>H.color i j=c),w := by
        simp only [←sum_filter]
        rw [sum_filter]
        have eq : (univ.filter (fun j=>H.color i j=c)).filter (fun j=>j∈S)=S.filter (fun j=>H.color i j=c) := by ext j; simp [and_comm]
        simp only [←sum_filter,eq]
      _ = _ := by simp
  apply Law.ext_mass; rintro ⟨c,j⟩
  rw [push_mass,sum_eq_single j]
  · simp only [Prod.mk.injEq,and_true,old,joint,mass]
    by_cases mem : j∈neighbors H i c
    · have ok := mem_filter.mp mem
      rw [sameNeighbor,uniformOr_hit _ ⟨j,mem⟩,uniform_mass,if_pos mem,if_pos ok.2,if_pos ok.1]
      field_simp [(show (neighbors H i c).card≠0 from card_ne_zero.mpr ⟨j,mem⟩)]
    · have rhs : ((neighbors H i c).card:ℝ)*w*(sameNeighbor H i c).mass j=0 := by
        by_cases full : (neighbors H i c).Nonempty
        · simp [sameNeighbor,uniformOr_hit _ full,mem]
        · simp [not_nonempty_iff_eq_empty.mp full]
      rw [rhs]; by_cases eq : H.color i j=c
      · have out : j∉S := fun js=>mem (mem_filter.mpr ⟨js,eq⟩)
        simp [eq,out]
      · simp [eq]
  · intro k _ ne; simp [ne]
  · simp

theorem mean_neighbors (h : 2≤Fintype.card I) (H : Graph I r) (i : I) (f : Option (Fin r)→I→ℝ) :
    mean (other i) (fun j=>f (H.color i j) j)=mean (neighborMark H i) (fun c=>mean (sameNeighbor H i c) (f c)) := by
  have eq := congrArg (fun D=>mean D (fun z=>f z.1 z.2)) (neighbor_disintegration h H i)
  simpa only [mean_push,mean_joint,Function.comp_apply,Function.comp_def] using eq

def coloredBase (H : Graph I r) (A : I→Law V) := mixture (indexLaw I) (fun i=>joint (A i) (fun _=>neighborMark H i))
def coloredKernel (H : Graph I r) (A : I→Law V) (xc : V×Option (Fin r)) := mixture (sameNeighbor H (identify A xc.1) xc.2) A
def collectTag (z : (V×V)×Option (Fin r)) := ((z.1.1,z.2),z.1.2)

theorem modelColor_kernel (h : 2≤Fintype.card I) (H : Graph I r) (A : I→Law V)
    (disj : ∀i j,i≠j→Disjoint (support (A i)) (support (A j))) :
    push (modelColor H A) collectTag=joint (coloredBase H A) (coloredKernel H A) := by
  apply law_ext_mean; intro f
  rw [mean_push,modelColor,mean_mixture,edgeIndices,mean_joint,mean_joint,coloredBase,mean_mixture]
  apply mean_congr_pos; intro i _
  rw [mean_joint]
  calc
    _ = mean (other i) (fun j=>mean (A i) (fun x=>mean (A j) (fun y=>f ((x,H.color i j),y)))) := by
      apply mean_congr_pos; intro j _; rw [mean_push,iid2,mean_joint]; rfl
    _ = mean (A i) (fun x=>mean (other i) (fun j=>mean (A j) (fun y=>f ((x,H.color i j),y)))) := mean_swap ..
    _ = _ := by
      apply mean_congr_pos; intro x px
      rw [mean_neighbors h H i (fun c j=>mean (A j) (fun y=>f ((x,c),y)))]
      apply mean_congr_pos; intro c _
      change _=mean (mixture (sameNeighbor H (identify A x) c) A) _
      rw [identify_hit A disj i x px,mean_mixture]

end
end ColorfulKK.Stability
