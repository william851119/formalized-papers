import ColorfulKK.ColorMajority

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Nonempty I] [Fintype V] {r : ℕ}

def firstError (G : Graph V r) (A : I→Law V) (i j : I) := mean (A i) (fun x=>mean (A i) (fun w=>
  mean (A j) (fun y=>mismatchColor (G.color x y) (G.color w y))))

omit [Fintype I] [Nonempty I] in
theorem square_split (G : Graph V r) (A : I→Law V) (i j : I) :
    squareError G A i j≤firstError G A i j+firstError G A j i := by
  let L := A i
  let R := A j
  let bad (x y w z : V) := mismatchColor (G.color x y) (G.color w z)
  have shape : squareError G A i j=mean L (fun x=>mean R (fun y=>mean L (fun w=>mean R (bad x y w)))) := by
    simp only [squareError,edgeLaw,iid2,mean_push,mean_joint,Function.comp_apply]
    rfl
  rw [shape]
  calc
    _ ≤ mean L (fun x=>mean R (fun y=>mean L (fun w=>
        mismatchColor (G.color x y) (G.color w y)+mean R (fun z=>mismatchColor (G.color y w) (G.color z w))))) := by
      apply mean_le; intro x; apply mean_le; intro y; apply mean_le; intro w
      rw [←mean_const R (mismatchColor (G.color x y) (G.color w y)),←mean_add]
      apply mean_le; intro z
      change mismatchColor _ _≤_+_
      rw [G.symm y w,G.symm z w]
      exact mismatch_triangle ..
    _ = _ := by
      simp only [mean_add,mean_const]
      congr 1
      · apply mean_congr_pos; intro x _; exact mean_swap ..
      · apply mean_congr_pos; intro y _; exact mean_swap ..

theorem edgeIndices_symmetric (h : 2≤Fintype.card I) (f : I×I→ℝ) :
    mean (edgeIndices (I:=I)) (f ∘ Prod.swap)=mean edgeIndices f := by
  simp only [mean,Fintype.sum_prod_type,Function.comp_apply,Prod.swap_prod_mk,edgeIndices_mass h]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  by_cases eq : i=j <;> simp [eq,Ne.symm]

theorem shared_first (G : Graph V r) (A : I→Law V) :
    mean (sharedTriple A) (indicator (Triangle.failedOne G))=mean edgeIndices (fun z=>firstError G A z.1 z.2) := by
  rw [sharedTriple,mean_mixture]
  apply mean_congr_pos; intro ij _
  rw [iid3,mean_joint,iid2,mean_joint]; rfl

theorem lemma6_27 (G : Graph V r) (A : I→Law V) (h : 2≤Fintype.card I) :
    mean edgeIndices (fun z=>squareError G A z.1 z.2) ≤ 2*mean (sharedTriple A) (indicator (Triangle.failedOne G)) := by
  have k := mean_le (edgeIndices (I:=I)) (fun z=>square_split G A z.1 z.2)
  rw [shared_first]
  have s := edgeIndices_symmetric h (fun z=>firstError G A z.1 z.2)
  change mean _ (fun z : I×I=>firstError G A z.2 z.1)=_ at s
  rw [mean_add,s] at k
  linarith

theorem lemma6_28 (hr : 0<r) (G : Graph V r) (A : I→Law V) (h : 2≤Fintype.card I) :
    averageWrong G (majority hr G A) A≤mean edgeIndices (fun z=>squareError G A z.1 z.2) := by
  change mean edgeIndices _≤_
  have bound (z : I×I) (p : 0<edgeIndices.mass z) :
      wrongColor G (majority hr G A) A z.1 z.2≤squareError G A z.1 z.2 := by
    obtain ⟨i,j⟩ := z
    apply majority_error
    change i≠j; intro eq; subst j; simp [edgeIndices_mass h] at p
  apply sum_le_sum; intro z _
  rcases (edgeIndices.nonneg z).eq_or_lt with zero|pos
  · simp [←zero]
  · exact mul_le_mul_of_nonneg_left (bound z pos) pos.le

theorem wrong_le_average (G : Graph V r) (H : Graph I r) (A : I→Law V) (h : 2≤Fintype.card I)
    (i j : I) (ne : i≠j) : wrongColor G H A i j≤(Fintype.card I:ℝ)*((Fintype.card I-1:ℕ):ℝ)*averageWrong G H A := by
  have nonneg (z : I×I) : 0≤edgeIndices.mass z*wrongColor G H A z.1 z.2 :=
    mul_nonneg (edgeIndices.nonneg _) (sum_nonneg (fun _ _=>(iid2 _ _).nonneg _))
  have one := single_le_sum (s:=univ) (fun z _=>nonneg z) (mem_univ (i,j))
  rw [edgeIndices_mass h,if_neg ne.symm] at one
  change _≤averageWrong G H A at one
  have hn : (0:ℝ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hm : (0:ℝ)<((Fintype.card I-1:ℕ):ℝ) := by exact_mod_cast (show 0<Fintype.card I-1 by omega)
  field_simp [hn.ne',hm.ne'] at one
  linarith

end
end ColorfulKK.Stability
