import BoxDichotomy.SweepBoundary
import Mathlib.Tactic.Ring

namespace BoxDichotomy.Sweep
open Finset
open scoped Classical
noncomputable section
variable {H : Type*} [Fintype H] {n T t : ℕ}

def BipFree {U W : Type*} (R : U→W→Prop) (t : ℕ) :=
  ¬ ∃ S : Finset U, ∃ B : Finset W,S.card=t ∧ B.card=t ∧ ∀ h∈S,∀ v∈B,R h v

/-- Count complete blocks over their entire lifetimes. At most t−1 queries
can cover a regular block, since all of them meet its same t vertical segments. -/
theorem sweep_count {A : ℕ→Finset (Fin n)} (C : Cover A T t) (time : H→ℕ) (Q : H→Finset (Fin n))
    (stop : ∀ h,time h≤T) (conv : ∀ h,ConvexRange (Q h))
    (free : BipFree (fun h v=>v∈A (time h)∩Q h) t) :
    (∑ h,(A (time h)∩Q h).card) ≤ 10*t*Fintype.card H + 10*t*T := by
  let F (h : H) := full C (time h) (Q h)
  let users (l : ℕ) := univ.filter fun h : H=>l∈F h
  have small (l : ℕ) (hl : l∈C.regular) : (users l).card≤t := by
    by_contra! big
    obtain ⟨S,sub,card⟩ := exists_subset_card_eq (s:=users l) big.le
    obtain ⟨B,hB,core⟩ := C.core l hl
    apply free
    refine ⟨S,B,card,hB,?_⟩
    intro h hh v hv
    have mem : l∈F h := (mem_filter.mp (sub hh)).2
    obtain ⟨_,live,contained⟩ := mem_filter.mp mem
    obtain ⟨reg,act⟩ := mem_inter.mp (core _ (stop h) live hv)
    exact mem_inter.mpr ⟨act,contained reg⟩
  have total : ∑h,(F h).card≤C.regular.card*t := by
    have size (h : H) : (F h).card=∑l∈C.regular,if l∈F h then 1 else 0 := by
      rw [←sum_filter]
      have eq : C.regular.filter (·∈F h)=F h := by
        ext l
        exact mem_filter.trans ⟨And.right,fun hl=>⟨(mem_filter.mp hl).1,hl⟩⟩
      simp [eq]
    simp_rw [size]
    rw [sum_comm]
    calc _ = ∑l∈C.regular,(users l).card := by
             apply sum_congr rfl
             intro l _
             rw [←sum_filter]
             simp [users]
         _ ≤ ∑_l∈C.regular,t := sum_le_sum small
         _ = _ := by simp
  calc _ ≤ ∑ h,(10*t+(F h).card*(5*t)) := sum_le_sum (fun h _=>query_count C (stop h) _ (conv h))
       _ = 10*t*Fintype.card H + (∑h,(F h).card)*(5*t) := by
         rw [sum_add_distrib,←Finset.sum_mul (f:=fun h : H=>(F h).card)]
         simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
         ring
       _ ≤ 10*t*Fintype.card H + (2*T)*(5*t) :=
         Nat.add_le_add_left (Nat.mul_le_mul_right _ (total.trans C.budget)) _
       _ = _ := by ring

end
end BoxDichotomy.Sweep
