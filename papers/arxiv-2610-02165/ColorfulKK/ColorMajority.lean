import ColorfulKK.ColorAgreement

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {X V I : Type*} [Fintype X] [Fintype V] [Fintype I] [Nonempty I] {r : ℕ}

theorem mean_const (P : Law X) (c : ℝ) : mean P (fun _=>c)=c := by simp [mean,←sum_mul,P.total]
theorem mean_add (P : Law X) (f g : X→ℝ) : mean P (fun x=>f x+g x)=mean P f+mean P g := by simp [mean,mul_add,sum_add_distrib]
theorem mean_le (P : Law X) {f g : X→ℝ} (h : ∀x,f x≤g x) : mean P f≤mean P g :=
  sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (h x) (P.nonneg x))

def mismatchColor (a b : Option (Fin r)) : ℝ := indicator (fun q=>¬Agree q.1 q.2) (a,b)
theorem mismatch_triangle (a b c : Option (Fin r)) : mismatchColor a c≤mismatchColor a b+mismatchColor b c := by
  unfold mismatchColor indicator
  dsimp only
  by_cases h : Agree a b <;> by_cases j : Agree b c <;> by_cases k : Agree a c <;> simp_all
  exact (k (agree_trans h j)).elim

def edgeLaw (G : Graph V r) (A : I→Law V) (i j : I) := push (iid2 (A i) (A j)) (fun z=>G.color z.1 z.2)

omit [Nonempty I] [Fintype I] in
theorem edgeLaw_comm (G : Graph V r) (A : I→Law V) (i j : I) : edgeLaw G A i j=edgeLaw G A j i := by
  apply law_ext_mean; intro f
  simp only [edgeLaw,iid2,mean_push,mean_joint,Function.comp_apply]
  rw [mean_swap (A i) (A j)]
  simp only [G.symm]

def mode (hr : 0<r) (D : Law (Option (Fin r))) : Fin r :=
  ((univ : Finset (Fin r)).exists_max_image (fun c=>D.mass (some c)) ⟨⟨0,hr⟩,mem_univ _⟩).choose

theorem mass_le_mode (hr : 0<r) (D : Law (Option (Fin r))) (c : Fin r) : D.mass (some c)≤D.mass (some (mode hr D)) :=
  ((univ : Finset (Fin r)).exists_max_image (fun c=>D.mass (some c)) ⟨⟨0,hr⟩,mem_univ _⟩).choose_spec.2 c (mem_univ c)

theorem mode_bound (hr : 0<r) (D : Law (Option (Fin r))) :
    mean D (indicator (fun a=>a≠some (mode hr D)))≤mean D (fun a=>mean D (mismatchColor a)) := by
  let c := mode hr D
  have err (j : Fin r) : mean D (indicator (fun b=>b≠some j))=1-D.mass (some j) := by
    have eq : indicator (fun b=>b≠some j)=fun b=>(1:ℝ)-(if b=some j then 1 else 0) := by
      funext b; by_cases h : b=some j <;> simp [indicator,h]
    simp [eq,mean,mul_sub,sum_sub_distrib,D.total]
  rw [err]
  change 1-D.mass (some c)≤_
  rw [←mean_const D (1-D.mass (some c))]
  apply mean_le; intro a
  cases a with
  | none =>
    have eq : mismatchColor (none : Option (Fin r))=(fun _=>1) := by funext t; simp [mismatchColor,indicator,Agree]
    rw [eq,mean_const]; linarith [D.nonneg (some c)]
  | some j =>
    have eq : mismatchColor (some j)=indicator (fun b=>b≠some j) := by
      funext t; simp [mismatchColor,indicator,Agree]
    rw [eq,err]; linarith [mass_le_mode hr D j]

def majority (hr : 0<r) (G : Graph V r) (A : I→Law V) : Graph I r where
  color i j := if i=j then none else some (mode hr (edgeLaw G A i j))
  symm i j := by by_cases h : i=j <;> simp [h,Ne.symm,edgeLaw_comm G A i j]
  loopless i := by simp

def squareError (G : Graph V r) (A : I→Law V) (i j : I) :=
  mean (edgeLaw G A i j) (fun c=>mean (edgeLaw G A i j) (mismatchColor c))

omit [Fintype I] [Nonempty I] in
theorem majority_error (hr : 0<r) (G : Graph V r) (A : I→Law V) {i j : I} (ne : i≠j) :
    wrongColor G (majority hr G A) A i j≤squareError G A i j := by
  have h := mode_bound hr (edgeLaw G A i j)
  change _≤mean _ _
  refine le_trans (le_of_eq ?_) h
  rw [wrongColor,edgeLaw,mean_push]
  simp [eventMass,mean,sum_filter,majority,ne,edgeLaw,indicator,mul_ite]

end
end ColorfulKK.Stability
