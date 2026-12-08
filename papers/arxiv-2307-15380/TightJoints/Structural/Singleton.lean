import TightJoints.Structural.SeparatingPolynomial
import TightJoints.Structural.Hyperplanes

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section

/-- On the endpoint M=d there is only one joint. The conclusion of Lemma 4.2
holds there immediately, independently of line multiplicities. -/
theorem shareAll_singleton {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d} (tight : Tight C (d:ℝ)) : ShareAll C := by
  have h : Fintype.card P=1 := by exact_mod_cast (show (Fintype.card P:ℝ)=1 by simp [tight.points])
  haveI : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp h.le
  intro p q i j eq
  obtain rfl : p=q := Subsingleton.elim p q
  rw [C.pick_injective p eq]

private def twoAxes : Configuration ℚ Unit (Fin 2) 2 where
  point _ := 0
  distinct := fun _ _ _ => Subsingleton.elim _ _
  base _ := 0
  direction i := axis i
  pick _ i := i
  incident _ _ := ⟨0,by simp⟩
  independent _ := by
    have eq : (fun i : Fin 2 => (axis i : Fin 2→ℚ))=⇑(Pi.basisFun ℚ (Fin 2)) := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Pi.basisFun_apply,axis,Pi.single_apply]
    rw [eq]
    exact (Pi.basisFun ℚ (Fin 2)).linearIndependent

/-- The hypotheses on the polynomial in Lemma 4.4 do not imply positive line
multiplicity at M=d=2. This applies at every n, for every positive tolerance
and the prescribed stopping time: X₀ⁿ has nonzero restriction to the first axis. -/
theorem singleton_zero_line_order (n k : ℕ) (kn : k≤n) :
    ∃ (C : Configuration ℚ Unit (Fin 2) 2) (t : ℕ) (f : Poly (Fin 2) ℚ),
      Tight C 2 ∧ visits n (fun _ : Unit => 1) (fun _ => 0) t ()=k ∧
      Separates (C:=C) n (fun _ => 0) () t f ∧ lineRestriction (C.base 0) (C.direction 0) f≠0 := by
  obtain ⟨t,_,ct⟩ := uniform_stopping_time kn (fun _ : Unit => 0)
  let f : Poly (Fin 2) ℚ := X 0^n
  have point : Vanishes n (twoAxes.point ()) f := by
    intro a ha
    rw [eval_hasse]
    change coeff a (shift (0 : Fin 2→ℚ) ((X 0)^n))=0
    have id' : (shift (0 : Fin 2→ℚ)).toAlgHom=AlgHom.id ℚ _ := by ext1 j; simp [shift]
    rw [show shift (0 : Fin 2→ℚ) ((X 0)^n)=(X 0)^n from DFunLike.congr_fun id' _,coeff_X_pow,if_neg]
    intro eq
    subst a
    simp at ha
  refine ⟨twoAxes,t,f,⟨by norm_num,?_,?_⟩,ct (),⟨pow_ne_zero _ (X_ne_zero _),
    (totalDegree_X_pow (R:=ℚ) 0 n).le,?_⟩,?_⟩
  · norm_num [CliquePowers.realChoose,CliquePowers.falling,Finset.prod_range_succ]
  · norm_num [CliquePowers.realChoose,CliquePowers.falling,Finset.prod_range_succ]
  · rintro ⟨⟩ a ha
    rw [if_pos rfl] at ha
    obtain ⟨_,s,hs,st,_⟩ := mem_filter.mp ha
    have low := (stage_lt_iff_order (fun (_ : Unit) => one_pos) (fun _ => 0) () s t).mp st
    rw [ct,hs] at low
    exact (twoAxes.vanishes_iff_jets ..).mp point a (low.trans_le kn)
  · change lineRestriction (0 : Fin 2→ℚ) (axis 0) ((X 0)^n)≠0
    simp [lineRestriction,axis,Polynomial.X_ne_zero]

end
end TightJoints.Structural
