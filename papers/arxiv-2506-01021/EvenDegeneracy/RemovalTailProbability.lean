import EvenDegeneracy.RemovalTailEvents

namespace EvenDegeneracy.UW.Schedule
open Finset Random Real Concentration CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V Z : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (D : Schedule V s)

/-- A finite stopped-process version of Proposition 4.3. The conditional hypotheses
are needed only on positive observation cells along previously successful runs. -/
theorem single_run (P : Law (SimpleGraph V)) {a n : ℕ} (ha : a≤D.targets.length)
    (size : D.targets.length≤n) (large : 16≤n) (obs : ℕ→SimpleGraph V→Z)
    (determines : ∀t G H,obs t G=obs t H → D.history t G=D.history t H)
    {e q cap : ℝ} (ep : 0≤e) (tiny : (n:ℝ)*e≤1) (qp : 0≤q)
    (room : (a:ℝ)+(D.targets.length-a:ℕ)/2+(n:ℝ)^(3/4:ℝ)≤cap)
    (unbiased : ∀ (t : ℕ) (lt : t<D.targets.length),a≤t → ∀ G,Succeeds (D.history t G) →
      ∀live : 0<prob P (fun H=>obs t H=obs t G),∀d,
        prob (condition P (fun H=>obs t H=obs t G) live) (fun H=>roundBit (D.next lt H)=d)≤1/2+e)
    (failure : ∀ (t : ℕ) (lt : t<D.targets.length),∀ G,Succeeds (D.history t G) →
      ((helpers (D.history t G)).length:ℝ)≤cap → ∀live : 0<prob P (fun H=>obs t H=obs t G),
        prob (condition P (fun H=>obs t H=obs t G) live) (fun H=>(D.next lt H).move=.failed)≤q) :
    1-((n:ℝ)+1)*(exp (-(sqrt n))+q)≤prob P (D.Within a ((n:ℝ)^(3/4:ℝ))) := by
  let T := (n:ℝ)^(3/4:ℝ)
  let far (G : SimpleGraph V) := ∃ k : Fin (D.targets.length-a+1),D.Far a T G k
  let failed (G : SimpleGraph V) := ∃ t : Fin D.targets.length,D.FailedAt cap G t
  have fe : prob P far≤((n:ℝ)+1)*exp (-(sqrt n)) := calc
    _ ≤ ∑ k : Fin (D.targets.length-a+1),prob P (fun G=>D.Far a T G k) := prob_union_le P _
    _ ≤ ∑ _ : Fin (D.targets.length-a+1),exp (-(sqrt n)) := sum_le_sum (fun k _=>
      D.prefix_tail_bound P a n size large obs determines ep tiny unbiased (by have := k.isLt; omega))
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show D.targets.length-a+1≤n+1 by omega)) (exp_pos _).le
  have fail (t : Fin D.targets.length) : prob P (fun G=>D.FailedAt cap G t)≤q := by
    let C (G : SimpleGraph V) := Succeeds (D.history t G) ∧ ((helpers (D.history t G)).length:ℝ)≤cap
    let T' (G : SimpleGraph V) := (D.next t.isLt G).move=.failed
    have transfer := prob_by_records P (obs t) C T' qp
      (fun G H eq=>by dsimp [C]; rw [determines t G H eq]) (fun G c=>failure t t.isLt G c.1 c.2)
    apply le_trans _ (transfer.trans (by simpa using mul_le_mul_of_nonneg_left (prob_le_one P C) qp))
    apply prob_mono P _ _
    exact fun G h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩
  have fs : prob P failed≤((n:ℝ)+1)*q := calc
    _ ≤ ∑ t : Fin D.targets.length,prob P (fun G=>D.FailedAt cap G t) := prob_union_le P _
    _ ≤ ∑ _ : Fin D.targets.length,q := sum_le_sum (fun i _=>fail i)
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show D.targets.length≤n+1 by omega)) qp
  have bound := prob_mono P (fun G=>¬D.Within a T G) (fun G=>far G ∨ failed G) (fun G no=>by
    by_contra! neither
    apply no
    exact D.within_of_good ha G (rpow_nonneg (Nat.cast_nonneg _) _) room
      (fun k le hk=>neither.1 ⟨⟨k,by omega⟩,hk⟩) (fun i hi=>neither.2 ⟨i,hi⟩))
  have both : prob P (fun G=>far G ∨ failed G)≤prob P far+prob P failed := by
    unfold prob
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro G _
    by_cases f : far G <;> by_cases z : failed G <;> simp [f,z,P.nonneg]
  rw [prob_compl] at bound
  dsimp only [T] at bound
  linarith

end
end EvenDegeneracy.UW.Schedule
