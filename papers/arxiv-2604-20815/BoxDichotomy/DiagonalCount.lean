import BoxDichotomy.DiagonalSegments
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BoxDichotomy.Diagonal.Axes
open Finset
open scoped Classical
noncomputable section
variable {I H : Type*} [Fintype I] [Nonempty I] [Fintype H] {n : I→ℕ}
variable (A : Axes I H n)

def FreeAxes (t : ℕ) := ¬∃ S : Finset H, ∃ T : (i:I)→Finset (Fin (n i)),
  S.card=t ∧ (∀i,(T i).card=t) ∧ ∀h∈S,∀w : Grid n,(∀i,w i∈T i)→A.Inc h w

omit [Fintype H] in
theorem slice_free {t : ℕ} (free : A.FreeAxes t) (b : Boundary n) :
    ¬∃ S : Finset H, ∃ T : Finset (Slice b), S.card=t ∧ T.card=t ∧
      ∀h∈S,∀w∈T,A.Inc h w.val := by
  rintro ⟨S,T,hS,hT,all⟩
  let Q (i : I) := T.image fun w=>w.val i
  apply free
  refine ⟨S,Q,hS,fun i=>(card_image_of_injective _ (slice_inj i)).trans hT,?_⟩
  intro h hh w hw
  have every (i : I) : ∃v∈T,v.val i=w i := mem_image.mp (hw i)
  constructor <;> intro i
  · obtain ⟨v,hv,eq⟩ := every i
    simpa only [eq] using (all h hh v hv).1 i
  · obtain ⟨v,hv,eq⟩ := every i
    simpa only [eq] using (all h hh v hv).2 i

def count := ∑ h : H,(univ.filter fun w : Grid n=>A.Inc h w).card

theorem decompose : A.count =
    ∑ b : Boundary n, ∑ h : H,(univ.filter fun w : Slice b=>A.Inc h w.val).card := by
  unfold count
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  simp only [card_filter]
  let e := Equiv.sigmaFiberEquiv (base (n:=n))
  have eq := e.sum_comp (fun w=>if A.Inc h w then 1 else (0:ℕ))
  rw [Fintype.sum_sigma] at eq
  exact eq.symm

theorem sum_slice_bound {t : ℕ} (bounds : ∀b : Boundary n,
    (∑ h : H,(univ.filter fun w : Slice b=>A.Inc h w.val).card) ≤ 27*t*(Fintype.card H+Fintype.card (Slice b))) :
    A.count ≤27*t*(Fintype.card H*(∑ i,∏j∈univ.erase i,n j)+∏i,n i) := by
  rw [A.decompose]
  apply (sum_le_sum (s:=univ) fun b _=>bounds b).trans
  simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,slice_count]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (boundary_card n)) _)

end
end BoxDichotomy.Diagonal.Axes
