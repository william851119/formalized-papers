import HypergraphJoints.AxisKernels
import HypergraphJoints.Weights
import HypergraphJoints.JointBounds

namespace HypergraphJoints.Axis.Axes
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {d r : ℕ} (S : Axes d r) {V : Fin d→Type*} [∀j,Fintype (V j)]

omit [∀j,Fintype (V j)] in
private theorem agree_iff (x y : ∀j,V j) (i : Fin r) :
    agree (fun j => j∈S.coords i) x y ↔ S.restrict x i=S.restrict y i := by
  constructor
  · exact fun h => funext fun j => h j.val j.prop
  · exact fun h j hj => congrFun h ⟨j,hj⟩

/-- Section 6.3. The configurations from Section 6 admit both unit point normalization
and unit flat budgets. This direct conditional-probability proof applies to repeated flat copies. -/
theorem unit_allocation (f : (i : Fin r)→S.Fiber (V:=V) i→ℕ) (hd : 0<d) (w : Fin r→ℝ)
    (nn : ∀i,0≤w i) (cover : ∀j,1≤∑ i,if j∈S.coords i then w i else 0) (P : Law (S.Supported f)) :
    ∃ b : S.Supported f→(i : Fin r)→S.Copies f i→ℝ,
    (∀x i l,0≤b x i l) ∧ (∀x i l,S.point f x∉S.copyFlat f i l → b x i l=0) ∧
    (∀i l,(∑x,b x i l)≤1) ∧ (∀x T,S.pattern.Forms (S.Copies f) (S.copyFlat f) (S.point f x) T →
      P.mass x ≤ (∏e,(b x e.1 (T e))^(S.weights w e))^(1/(S.pattern.total (S.weights w)-1))) := by
  let μ := push P Subtype.val
  have total : S.pattern.total (S.weights w)=∑i,w i := by rw [←S.pattern.sum_subtotal]; simp only [S.subtotal]
  have big := S.pattern.one_lt_total (S.covers nn cover) hd
  rw [total] at big
  obtain ⟨b,bn,cap,joint⟩ := kernel_allocation d V (fun i j => j∈S.coords i) w big (fun j => by
    apply (cover j).trans_eq
    apply sum_congr rfl
    intro i _
    by_cases yes : j∈S.coords i <;> simp [yes]) μ
  let B (x : S.Supported f) (i : Fin r) (l : S.Copies f i) := if S.restrict x.val i=l.1 then b i x.val else 0
  refine ⟨B,fun x i l => by dsimp only [B]; split <;> first | apply bn | exact le_rfl,?_,?_,?_⟩
  · intro x i l off
    exact if_neg (mt (S.mem_copyFlat f x i l).mpr off)
  · intro i l
    by_cases hits : ∃q : S.Supported f,S.restrict q.val i=l.1
    · obtain ⟨q,hq⟩ := hits
      let g (x : ∀j,V j) := if agree (fun j=>j∈S.coords i) x q.val then b i x else 0
      have eq (x : S.Supported f) : B x i l=g x.val := by simp [B,g,S.agree_iff,hq]
      simp only [eq]
      rw [←Finset.sum_image (f:=g) (g:=Subtype.val) (s:=(univ : Finset (S.Supported f))) (fun _ _ _ _ h => Subtype.ext h)]
      apply le_trans _ (cap i q.val)
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro x _ _
      dsimp only [g]
      split <;> first | apply bn | exact le_rfl
    · have miss (x : S.Supported f) := not_exists.mp hits x
      simp [B,miss]
  · intro x T forms
    have hit (e : S.pattern.Edge) := (S.mem_copyFlat f x e.1 (T e)).mp (forms.contains _ _ e)
    have reduce : (∏e,(B x e.1 (T e))^(S.weights w e))=∏i,(b i x.val)^(w i) := by
      simp only [B,hit,if_true,weights,Fintype.prod_sigma,Fintype.prod_unique]
    have same : μ.mass x.val = P.mass x := by
      rw [show μ = push P Subtype.val from rfl,push_mass]
      rw [sum_eq_single x]
      · simp only [if_true]
      · intro y _ ne
        exact if_neg (fun eq => ne (Subtype.ext eq))
      · simp
    have positive := sub_pos.mpr big
    have result := Real.rpow_le_rpow (rpow_nonneg (μ.nonneg x.val) _) (joint x.val) (one_div_pos.mpr positive).le
    rw [←rpow_mul (μ.nonneg x.val),mul_one_div_cancel positive.ne',rpow_one,same] at result
    rwa [reduce,total]

end
end HypergraphJoints.Axis.Axes
