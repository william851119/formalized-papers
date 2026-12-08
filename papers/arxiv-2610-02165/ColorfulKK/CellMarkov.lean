import ColorfulKK.ColoredRefresh

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Nonempty I] [Fintype V]

def identify (A : I→Law V) (x : V) : I :=
  if h : ∃i,0<(A i).mass x then h.choose else Classical.choice inferInstance

theorem identify_hit (A : I→Law V) (disj : ∀i j,i≠j→Disjoint (support (A i)) (support (A j)))
    (i : I) (x : V) (px : 0<(A i).mass x) : identify A x=i := by
  have ex : ∃i,0<(A i).mass x := ⟨i,px⟩
  rw [identify,dif_pos ex]
  by_contra ne
  exact disjoint_left.mp (disj _ _ ne) ((mem_support ..).mpr ex.choose_spec) ((mem_support ..).mpr px)

def sameKernel (A : I→Law V) (x : V) := A (identify A x)
def otherKernel (A : I→Law V) (x : V) := mixture (other (identify A x)) A

theorem diagonal_kernel (A : I→Law V) (disj : ∀i j,i≠j→Disjoint (support (A i)) (support (A j))) :
    modelDiagonal A=joint (modelSingle A) (sameKernel A) := by
  apply law_ext_mean; intro f
  rw [modelDiagonal,mean_mixture,mean_joint,modelSingle,mean_mixture]
  apply mean_congr_pos; intro i _
  rw [iid2,mean_joint]
  apply mean_congr_pos; intro x px
  simp [sameKernel,identify_hit A disj i x px]

theorem pair_kernel (A : I→Law V) (disj : ∀i j,i≠j→Disjoint (support (A i)) (support (A j))) :
    modelPair A=joint (modelSingle A) (otherKernel A) := by
  apply law_ext_mean; intro f
  rw [modelPair,mean_mixture,edgeIndices,mean_joint,mean_joint,modelSingle,mean_mixture]
  apply mean_congr_pos; intro i _
  calc
    _ = mean (other i) (fun j=>mean (A i) (fun x=>mean (A j) (fun y=>f (x,y)))) := by
      apply mean_congr_pos; intro j _; rw [iid2,mean_joint]
    _ = mean (A i) (fun x=>mean (other i) (fun j=>mean (A j) (fun y=>f (x,y)))) := mean_swap ..
    _ = _ := by
      apply mean_congr_pos; intro x px
      rw [otherKernel,identify_hit A disj i x px,mean_mixture]

theorem fork_marginalized {B T : Type*} [Fintype B] [Fintype T] (P : Law B) (t : B→T) (y : B→V)
    (K : T→Law V) :
    push (joint P (K ∘ t)) (fun z=>((t z.1,z.2),y z.1)) =
    fork (push P t) K (rowLaw P t y) := by
  let obs (a : B) := (t a,y a)
  have law : push P obs=joint (push P t) (rowLaw P t y) :=
    (resample_pair P t y).symm.trans (joint_observe P t (rowLaw P t y))
  apply law_ext_mean; intro f
  rw [mean_push,mean_joint,fork,mean_joint,mean_joint]
  let g (z : T×V) := mean (K z.1) (fun w=>f ((z.1,w),z.2))
  change mean P (g ∘ obs)=_
  rw [←mean_push,law,mean_joint]
  apply mean_congr_pos; intro b _
  exact mean_swap (rowLaw P t y b) (K b) (fun y w=>f ((b,w),y))

def sharedTriple (A : I→Law V) := mixture (edgeIndices (I:=I))
  (fun ij=>iid3 (A ij.1) (A ij.1) (A ij.2))

theorem shared_kernel (A : I→Law V) (disj : ∀i j,i≠j→Disjoint (support (A i)) (support (A j))) :
    sharedTriple A=fork (modelSingle A) (sameKernel A) (otherKernel A) := by
  apply law_ext_mean; intro f
  rw [sharedTriple,mean_mixture,edgeIndices,mean_joint,fork,mean_joint,mean_joint,modelSingle,mean_mixture]
  apply mean_congr_pos; intro i _
  calc
    _ = mean (other i) (fun j=>mean (A i) (fun x=>mean (A i) (fun w=>mean (A j) (fun y=>f ((x,w),y))))) := by
      apply mean_congr_pos; intro j _; rw [iid3,mean_joint,iid2,mean_joint]
    _ = mean (A i) (fun x=>mean (other i) (fun j=>mean (A i) (fun w=>mean (A j) (fun y=>f ((x,w),y))))) := mean_swap ..
    _ = _ := by
      apply mean_congr_pos; intro x px
      rw [sameKernel,identify_hit A disj i x px]
      rw [mean_swap (other i) (A i)]
      apply mean_congr_pos; intro w _
      rw [otherKernel,identify_hit A disj i x px,mean_mixture]

end
end ColorfulKK.Stability
