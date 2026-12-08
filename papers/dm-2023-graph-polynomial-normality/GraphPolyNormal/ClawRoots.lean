import GraphPolyNormal.PairWeights
import GraphPolyNormal.ClawDegree
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace GraphPolyNormal
open Finset SimpleGraph Complex Polynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

namespace Indep

private theorem flux_zero {S : Finset V} {z : ℂ} (zero : value G S z=0) :
    (∑a∈pairs G S,imbalance a*weight z a)=0 := by
  let I := independentSets G S
  have bar : (∑a∈I,(conj z)^a.card)=0 := by simpa [value,I] using congrArg conj zero
  change (∑a∈I ×ˢ I,((a.1.card:ℂ)-a.2.card)*(z^a.1.card*(conj z)^a.2.card))=0
  calc
    _ = (∑a∈I,(a.card:ℂ)*z^a.card)*(∑b∈I,(conj z)^b.card) -
        (∑a∈I,z^a.card)*(∑b∈I,(b.card:ℂ)*(conj z)^b.card) := by
      rw [sum_product,sum_mul,sum_mul,←sum_sub_distrib]
      apply sum_congr rfl; intro a _
      rw [mul_sum,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl; intro b _; ring
    _ = 0 := by rw [bar,show (∑a∈I,z^a.card)=0 from zero]; ring

private def scale (u : Pair V) (z : ℂ) : ℝ :=
  if u.1.card=u.2.card then 0 else (normSq z)^min u.1.card u.2.card

private theorem im_weight {S : Finset V} (free : ClawFree G) {u : Pair V} (mem : u∈shores G S) (z : ℂ) :
    (imbalance u*weight z u).im=z.im*scale u z := by
  obtain ⟨⟨a,b⟩,dis,conn⟩ := mem_shores.mp mem
  have l := (mem_independentSets.mp a).2
  have r := (mem_independentSets.mp b).2
  have lr := shore_bound free dis l r conn
  have rl := shore_bound free dis.symm r l (union_comm u.1 u.2 ▸ conn)
  have eval (k : ℕ) : z^k * (conj z)^k = (normSq z:ℂ)^k := by rw [←mul_pow,mul_conj]
  by_cases same : u.1.card=u.2.card
  · simp [imbalance,scale,same]
  rcases lt_or_gt_of_ne same with lt|gt
  · have eq : u.2.card=u.1.card+1 := by omega
    have neg : imbalance u = -1 := by simp [imbalance,eq]
    have w : weight z u=(normSq z:ℂ)^u.1.card * conj z := by
      rw [weight,eq,pow_succ,←mul_assoc,eval]
    simp [scale,same,min_eq_left lt.le,neg,w,←Complex.ofReal_pow,mul_comm]
  · have eq : u.1.card=u.2.card+1 := by omega
    have one : imbalance u=1 := by simp [imbalance,eq]
    have w : weight z u=z*(normSq z:ℂ)^u.2.card := by
      rw [weight,eq,pow_succ',mul_assoc,eval]
    simp [scale,same,min_eq_right gt.le,one,w,←Complex.ofReal_pow]

theorem nonzero_off_real (free : ClawFree G) (z : ℂ) (nonreal : z.im≠0) (S : Finset V) : value G S z≠0 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    intro root
    obtain empty|⟨x,xs⟩ := S.eq_empty_or_nonempty
    · subst S
      have clear : independentSets G ∅={∅} := by
        ext a; simp [IsIndepSet]; rintro rfl; simp
      simp [value,clear] at root
    let summand (u : Pair V) := scale u z * normSq (value G (outside G S (u.1∪u.2)) z)
    have positive : 0<∑u∈shores G S,summand u := by
      apply sum_pos'
      · intro u _
        exact mul_nonneg (by unfold scale; split; exact le_rfl; exact pow_nonneg (normSq_nonneg _) _) (normSq_nonneg _)
      · let u : Pair V := ({x},∅)
        have piece : u∈shores G S := by
          simp [u,mem_shores,mem_independentSets,xs,IsIndepSet,singleton_connected]
        have sub : outside G S (u.1∪u.2) ⊂ S := (filter_subset ..).ssubset_of_not_subset (fun inc=>
          (mem_outside.mp (inc xs)).2.1 (mem_union_left _ (mem_singleton_self x)))
        have nz := ih _ ((card_lt_card sub).trans_le hn.le) _ rfl
        exact ⟨u,piece,by simpa [summand,u,scale] using normSq_pos.mpr nz⟩
    have flux := (flux_zero root).symm.trans (exchange_identity G S z)
    have im := congrArg Complex.im flux
    have scalar (w : ℂ) (r : ℝ) : (w*(r:ℂ)).im=w.im*r := by simp [Complex.mul_im]
    simp only [zero_im,Complex.im_sum,Complex.mul_conj,scalar] at im
    have eq : (0:ℝ)=z.im * ∑u∈shores G S,summand u := by
      rw [mul_sum]
      refine im.trans (sum_congr rfl (fun u hu=>?_))
      rw [im_weight free hu]
      exact mul_assoc ..
    exact (mul_ne_zero nonreal positive.ne') eq.symm

end Indep

/-- Real-rootedness for claw-free graphs, used in Remarks 3.2 and 3.3.
The bipartite-component argument is proved here for the actual independent sets. -/
theorem independence_splits [Fintype V] (free : ClawFree G) : (independencePolynomial G).Splits := by
  apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  have root := (Polynomial.mem_roots'.mp hz).2
  change eval z ((independencePolynomial G).map Complex.ofRealHom)=0 at root
  rw [←eval₂_eq_eval_map] at root
  have ev : Indep.value G univ z=0 := by
    simpa only [independencePolynomial,indepOn,eval₂_finsetSum,eval₂_X_pow,Indep.value] using root
  have real : z.im=0 := by_contra (fun h=>(Indep.nonzero_off_real free z h univ) ev)
  exact ⟨z.re,Complex.ext rfl (by simpa using real.symm)⟩

/-- Godsil's real-rootedness assertion in Lemma 3.1, via the line graph. -/
theorem lemma3_1 [Fintype V] (G : SimpleGraph V) : (matchingPolynomial G).Splits :=
  independence_splits (lineGraph_clawFree G)

end
end GraphPolyNormal
