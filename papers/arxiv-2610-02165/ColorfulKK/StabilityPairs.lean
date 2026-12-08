import ColorfulKK.StabilityScale
import ColorfulKK.DistinctPairModel

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real Stability
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))
variable (sym : G.Symmetric P) (s : Scale r (slack G P))
include sym s

theorem lemma6_25 :
    ∃a,0<P.mass a ∧
      (∀i j : SplitCell G a,i≠j → Disjoint (support (splitLaws G P a i)) (support (splitLaws G P a j))) ∧
      tv (sourcePair G P) (modelDiagonal (splitLaws G P a))≤18*(r:ℝ)^2*sqrt (slack G P) := by
  obtain ⟨a,pa,good⟩ := choose_triangle G P s.colors sym
  refine ⟨a,pa,?_,?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro v hi hj
    have each (k : SplitCell G a) (mem : v∈support (splitLaws G P a k)) :
        Candidate G k.1 a v ∧ marker G k.1 a v=k.2.val := by
      have cpos := good_mark_positive G P s.colors a k.1 k.2.1 k.2.prop good (goodError_small G P sym s k.1 a)
      have hc := mem_filter.mp (cellRow_subset G P a pa sym k.1 k.2.val cpos mem)
      exact ⟨(mem_fiber G ..).mp hc.1,hc.2⟩
    obtain ⟨i,ci⟩ := i
    obtain ⟨j,cj⟩ := j
    have l := each ⟨i,ci⟩ hi
    have m := each ⟨j,cj⟩ hj
    have eq := candidate_unique G i j a v l.1 m.1
    subst j
    exact ne (congrArg (Sigma.mk i) (Subtype.ext (l.2.symm.trans m.2)))
  · have bound := lemma6_25_at G P s.colors sym s.half a good
    have c := s.cast
    have enlarg := mul_le_mul_of_nonneg_right (show 1≤(r:ℝ)^2 by nlinarith) (sqrt_nonneg (slack G P))
    linarith [goodError_bound G P sym s,s.error_le_root]

omit sym s in
theorem pair_first : push (sourcePair G P) Prod.fst=push P (G.vertex 0) := by
  rw [sourcePair_law,joint_fst]

omit sym s in
theorem lemma6_25_single {I : Type*} [Fintype I] [Nonempty I] (A : I→Law V) :
    tv (push P (G.vertex 0)) (modelSingle A)≤tv (sourcePair G P) (modelDiagonal A) := by
  simpa only [pair_first,diag_fst] using tv_push (sourcePair G P) (modelDiagonal A) Prod.fst

theorem lemma6_26 {I : Type*} [Fintype I] [Nonempty I] (A : I→Law V)
    (num : Fintype.card I=(r-1)^2)
    (same : tv (sourcePair G P) (modelDiagonal A)≤18*(r:ℝ)^2*sqrt (slack G P)) :
    tv (push P (G.pair 0 1)) (modelPair A)≤168*(r:ℝ)^2*sqrt (slack G P) := by
  let X := push P (G.vertex 0)
  let Z := push (fullMix G P) (view (G.vertex 0))
  let p := (fullWeights G P).mass 0
  let q := (Fintype.card I:ℝ)⁻¹
  let root := sqrt (slack G P)
  let e := (r:ℝ)^2*root
  have cast := s.cast
  have enough : 2≤Fintype.card I := by rw [num]; have := s.colors; obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le this; subst r; simp [Nat.add_comm]; nlinarith
  have p0 : 0≤p := (fullWeights G P).nonneg 0
  have p1 : p≤1/2 := (first_weight_bounds G P sym s).2
  have q0 : 0≤q := (diagonal_weight_bounds (I:=I)).1
  have q1 : q≤1 := (diagonal_weight_bounds (I:=I)).2
  have diff : |p-q|≤4*slack G P := by
    have h := (lemma6_5c G P s.colors sym s.half).1
    have colors := s.colors
    simpa only [q,p,num,Nat.cast_pow,Nat.cast_sub (show 1≤r by omega),Nat.cast_one,one_div] using h
  have fullSplit : Z=binaryMix (1-p) (by linarith) (by linarith) (push P (G.pair 0 1)) (sourcePair G P) := by
    have ht : push (tailMix G P) (view (G.vertex 0))=push P (G.pair 0 1) := common_marginal _ _ _ _ (tail_pair G P sym)
    unfold Z
    rw [full_split,binaryMix,push_mix,ht]
    unfold sourcePair
    apply Law.ext_mass; intro x
    change p*_+(1-p)*_=(1-p)*_+(1-(1-p))*_
    ring
  have modelSplit : iid2 (modelSingle A) (modelSingle A)=
      binaryMix (1-q) (by linarith) (by linarith) (modelPair A) (modelDiagonal A) := by
    rw [independent_split enough]
    apply Law.ext_mass; intro x
    change q*_+(1-q)*_=(1-q)*_+(1-(1-q))*_
    ring
  have all : tv Z (iid2 X X)≤root := by
    have h := tv_push (fullMix G P) (freshIndependent G P) (view (G.vertex 0))
    have ide : push (freshIndependent G P) (view (G.vertex 0))=iid2 X X := joint_observe P (G.vertex 0) (fun _=>X)
    rw [ide] at h
    exact (h.trans (full_close G P s.colors sym)).trans s.root_half
  have marginal := (lemma6_25_single G P A).trans same
  have enlarge : root≤e := by
    have h := mul_le_mul_of_nonneg_right (show 1≤(r:ℝ)^2 by nlinarith) (sqrt_nonneg (slack G P))
    simpa [root,e] using h
  have jointBound : tv Z (iid2 (modelSingle A) (modelSingle A))≤37*e := by
    have h := tv_triangle Z (iid2 X X) (iid2 (modelSingle A) (modelSingle A))
    have m := iid2_change X (modelSingle A)
    rw [mul_assoc] at marginal
    change tv X _≤18*e at marginal
    linarith
  rw [fullSplit,modelSplit] at jointBound
  have epos : 0≤e := mul_nonneg (sq_nonneg _) (sqrt_nonneg _)
  have inv := corollary6_15 _ _ _ _ (show 0<1-p by linarith) (by linarith) (by linarith : 0≤1-q) (by linarith)
    (same.trans (by rw [mul_assoc]; change 18*e≤37*e; linarith)) jointBound
  rw [show 1-p-(1-q)=-(p-q) by ring,abs_neg] at inv
  have hdiff : |p-q|≤4*e := diff.trans (by linarith [s.error_le_root])
  refine inv.trans ((div_le_iff₀ (by linarith : 0<1-p)).mpr ?_)
  have h := mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)/2≤1-p) (mul_nonneg (by norm_num : (0:ℝ)≤168) epos)
  rw [mul_assoc (168:ℝ) ((r:ℝ)^2)]
  change 2*(37*e+|p-q|)≤168*e*(1-p)
  nlinarith

end
end ColorfulKK.Triangle
