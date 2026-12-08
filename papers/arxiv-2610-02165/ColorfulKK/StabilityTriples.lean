import ColorfulKK.TripleKernels

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real Stability
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

theorem lemma6_29 (H : Graph I r) (A : I→Law V) (hr : 3≤r) (sym : G.Symmetric P)
    (disj : ∀i j,i≠j→Disjoint (support (A i)) (support (A j))) :
    tv (push (tailMix G P) (tripleView G)) (modelTriple H A false)≤
      sqrt (slack G P/2)+3*tv (push P (G.pair 0 1)) (modelPair A) := by
  let Z := freshAtVertex G P
  have eq : push Z (tripleView G)=fork (push P (G.vertex 0)) (edgeRow G P) (edgeRow G P) :=
    resample_fork P (G.vertex 0) (G.vertex 1)
  have h := (tv_push (tailMix G P) Z (tripleView G)).trans (tail_close G P hr sym)
  have t := tv_triangle (push (tailMix G P) (tripleView G)) (push Z (tripleView G)) (modelTriple H A false)
  apply t.trans (add_le_add h ?_)
  rw [eq,model_false H A disj,edgePair_law,pair_kernel A disj]
  exact double_bound ..

theorem lemma6_32 (H : Graph I r) (A : I→Law V) (hr : 3≤r) (sym : G.Symmetric P)
    (num : 2≤Fintype.card I) (disj : ∀i j,i≠j→Disjoint (support (A i)) (support (A j))) :
    tv (push (extension G P 1) (tripleView G)) (modelTriple H A true)≤
      sqrt (((4*((r:ℝ)-1)+1)*slack G P)/2)+3*tv (push P (colorView G)) (modelColor H A) := by
  let t := colorBase G
  let K := rowLaw P t (G.vertex 1)
  let J := push P t
  let Z := sampledColor G P
  have pair : push (push P (colorView G)) collectTag=joint J K := by
    rw [push_comp]
    exact (resample_pair P t (G.vertex 1)).symm.trans (joint_observe P t K)
  have zview : push Z (tripleView G)=push (fork J K K) dropTag := by
    rw [←resample_fork P t (G.vertex 1),push_comp]; rfl
  have b := (tv_push (extension G P 1) Z (tripleView G)).trans (lemma6_31 G P hr sym)
  have tr := tv_triangle (push (extension G P 1) (tripleView G)) (push Z (tripleView G)) (modelTriple H A true)
  apply tr.trans (add_le_add b ?_)
  rw [zview,model_true num H A disj]
  refine (tv_push _ _ _).trans ((double_bound J (coloredBase H A) K (coloredKernel H A)).trans ?_)
  rw [←pair,←modelColor_kernel num H A disj]
  exact mul_le_mul_of_nonneg_left (tv_push _ _ collectTag) (by norm_num)

end
end ColorfulKK.Triangle
