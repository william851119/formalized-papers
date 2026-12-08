import KKEntropy.Joints.BalancingLayers
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace KKEntropy.Joints.Balance
open Finset Real
open scoped Classical
noncomputable section
variable {P L : Type*} [Fintype P] [Fintype L]

def mass (N : L→Finset P) (x : P→ℝ) (l : L) : ℝ := ∑ p∈N l, exp (x p)

omit [Fintype P] [Fintype L] in
theorem mass_pos (N : L→Finset P) (live : ∀l,(N l).Nonempty) (x : P→ℝ) (l : L) :
    0 < mass N x l := sum_pos (fun _ _ => exp_pos _) (live l)

/-- In logarithmic coordinates the balancing equations are precisely the critical
point equations of the log-sum-exp potential. -/
def potential (N : L→Finset P) (w : L→ℝ) (m : ℝ) (x : P→ℝ) : ℝ :=
  (∑ l,w l*log (mass N x l))-m*∑p,x p

theorem continuous_potential (N : L→Finset P) (live : ∀l,(N l).Nonempty) (w : L→ℝ) (m : ℝ) :
    Continuous (potential N w m) := by
  unfold potential
  refine (continuous_finsetSum _ (fun l _ => continuous_const.mul (?_ : Continuous (fun x : P→ℝ => log (mass N x l))))).sub ?_
  · apply Continuous.log _ (fun x => (mass_pos N live x l).ne')
    exact continuous_finsetSum _ (fun p _ => continuous_exp.comp (continuous_apply p))
  · exact continuous_const.mul (continuous_finsetSum _ (fun p _ => continuous_apply p))

/-- Adding a constant to all logarithms does not change the potential. -/
theorem potential_shift (N : L→Finset P) (live : ∀ l,(N l).Nonempty) (w : L→ℝ) (m : ℝ)
    (total : (∑ l,w l)=m*(Fintype.card P)) (x : P→ℝ) (a : ℝ) :
    potential N w m (fun p => x p+a)=potential N w m x := by
  have shift (l : L) : mass N (fun p => x p+a) l=mass N x l*exp a := by
    simp only [mass,exp_add,←sum_mul]
  simp only [potential,shift,log_mul (mass_pos N live x _).ne' (exp_pos a).ne',log_exp,mul_add,
    sum_add_distrib,←sum_mul,total,sum_const,card_univ,nsmul_eq_mul]
  ring

/-- On logarithmic weights normalized to have minimum zero, a strict cut
margin bounds the potential below by ε times the largest coordinate. -/
theorem potential_lower (N : L→Finset P) (live : ∀l,(N l).Nonempty) (w : L→ℝ) (wpos : ∀l,0≤w l)
    (m ε : ℝ) (ep : 0≤ε) (margin : ∀ S : Finset P,S.Nonempty → S≠univ →
      m*S.card+ε≤∑l∈touched N S,w l) (x : P→ℝ) (xp : ∀p,0≤x p) (xz : ∃p,x p=0) (p : P) :
    ε*x p≤potential N w m x := by
  classical
  choose top belongs max using (fun l => (N l).exists_max_image x (live l))
  let b (q:P) := (∑ l, if top l=q then w l else 0)-m
  have sum_b (S : Finset P) :
      ∑q∈S,b q = (∑l∈univ.filter (fun l => top l∈S),w l)-m*S.card := by
    simp only [b,sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [sum_comm,sum_filter,mul_comm m]
    congr 1
    apply sum_congr rfl
    intro l _
    simp
  have cuts (t : ℝ) (ht : 0<t) (has : ∃p,t≤x p) :
      ε≤∑ q∈univ.filter (fun q => t≤x q),b q := by
    let S := univ.filter (fun q => t≤x q)
    have sn : S.Nonempty := by obtain ⟨p,hp⟩ := has; exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    have proper : S≠univ := by
      obtain ⟨z,hz⟩ := xz
      intro ex
      have inS : z∈S := ex ▸ mem_univ z
      linarith [(mem_filter.mp inS).2]
    have eq : univ.filter (fun l => top l∈S) = touched N S := by
      ext l
      simp only [touched,mem_filter,mem_univ,true_and]
      constructor
      · exact fun h => ⟨top l,h,belongs l⟩
      · rintro ⟨v,hv,hl⟩
        exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hv).2).trans (max l v hl)⟩
    change ε ≤ ∑ q∈S,b q
    rw [sum_b,eq]
    linarith only [margin S sn proper]
  have low := level_bound b ep x xp cuts p
  have row (l : L) : x (top l) ≤ log (mass N x l) := by
    rw [←log_exp (x (top l))]
    exact log_le_log (exp_pos _) (single_le_sum (fun i _ => (exp_pos (x i)).le) (belongs l))
  have calc_b : ∑ q,b q*x q=(∑ l,w l*x (top l))-m*∑ q,x q := by
    simp only [b,sub_mul,sum_sub_distrib,sum_mul,←mul_sum]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro l _
    simp [ite_mul]
  rw [calc_b] at low
  exact low.trans (sub_le_sub_right (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (row l) (wpos l)) _)

theorem exists_min [Nonempty P] (N : L→Finset P) (live : ∀l,(N l).Nonempty)
    (w : L→ℝ) (wpos : ∀l,0≤w l) (m : ℝ) (total : (∑ l,w l)=m*(Fintype.card P))
    (cuts : ∀ S : Finset P,S.Nonempty → S≠univ → m*S.card<∑l∈touched N S,w l) :
    ∃ x : P→ℝ, ∀ y,potential N w m x≤potential N w m y := by
  classical
  obtain ⟨ε,ep,margin⟩ := uniform_margin N w m cuts
  let f := potential N w m
  let R := f 0/ε
  have lower (y : P→ℝ) := potential_lower N live w wpos m ε ep.le margin y
  have p0 := Classical.choice (inferInstance : Nonempty P)
  have fp : 0≤f 0 := by
    simpa using lower 0 (fun _ => le_rfl) ⟨p0,rfl⟩ p0
  let B := Set.Icc (fun _ : P => (0:ℝ)) (fun _ => R)
  have zero : (0:P→ℝ)∈B := ⟨le_rfl,fun _ => div_nonneg fp ep.le⟩
  obtain ⟨x,hx,least⟩ := (isCompact_Icc (a := fun _ : P => (0:ℝ)) (b := fun _ => R)).exists_isMinOn
    ⟨0,zero⟩ (continuous_potential N live w m).continuousOn
  refine ⟨x,fun y => ?_⟩
  by_cases good : f y≤f 0
  · obtain ⟨p,_,min⟩ := (univ : Finset P).exists_min_image y univ_nonempty
    let z (q:P) := y q+ -(y p)
    have same : f z=f y := potential_shift N live w m total y (-(y p))
    have pos (q : P) : 0≤z q := by dsimp [z]; linarith only [min q (mem_univ _)]
    have z0 : z p=0 := by simp [z]
    have wz : z∈B := by
      refine ⟨pos,fun q => (le_div_iff₀ ep).mpr ?_⟩
      rw [mul_comm]
      exact (lower z pos ⟨p,z0⟩ q).trans (same.trans_le good)
    exact (least wz).trans_eq same
  · exact (least zero).trans (le_of_not_ge good)

end
end KKEntropy.Joints.Balance
