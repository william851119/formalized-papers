import KKEntropy.Joints.PolytopeSmooth
import KKEntropy.Joints.PolytopePermutation

namespace KKEntropy.Joints
open MeasureTheory Set
noncomputable section
variable {d : ℕ}

def mean (β : Fin d→ℝ) := (∑ i, β i)/d

private def budget (d : ℕ) (z : ℝ) : Set (Fin d→ℝ) :=
  Icc 0 (fun _ => 1) ∩ {a | ∑ i,a i=z}

private theorem compact_budget (d : ℕ) (z : ℝ) : IsCompact (budget d z) :=
  isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

private theorem improve {k : ℕ} {a : Fin (k+2)→ℝ} {z : ℝ} (ha : a∈budget (k+2) z)
    (pos : ∀ i, 0<a i) {i j : Fin (k+2)} (diff : a i≠a j) :
    ∃ w∈budget (k+2) z, polyVolume a 1<polyVolume w 1 := by
  obtain ⟨e,h0,h1⟩ := order_pair i j (fun h => diff (congrArg a h))
  let t (l : Fin k) := a (e l.succ.succ)
  let m := (a i+a j)/2
  have reorder : a∘e=paired (a i) (a j) t := by
    funext l
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun _ => rfl) l) l
    · simp [Function.comp_apply,h0,paired]
    · exact congrArg a h1
  have sum : (∑ l, (paired (a i) (a j) t) l)=z :=
    by rw [←reorder]; exact (Equiv.sum_comp e a).trans ha.2
  refine ⟨paired m m t,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro l
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun x => (pos (e x.succ.succ)).le) l) l
    all_goals change 0≤m; dsimp [m]; linarith [pos i,pos j]
  · intro l
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun x => ha.1.2 (e x.succ.succ)) l) l
    all_goals change m≤1; dsimp [m]; linarith [ha.1.2 i,ha.1.2 j]
  · change (∑ l,paired m m t l)=z
    simp only [paired,Fin.sum_univ_succ,Fin.cons_succ,Fin.cons_zero] at sum ⊢
    dsimp [m]; linarith
  · rw [←volume_permute a e,reorder]
    exact paired_smoothing_strict ⟨(pos i).le,ha.1.2 i⟩ ⟨(pos j).le,ha.1.2 j⟩ diff t (fun _ => pos _)

private theorem maximal_constant {z : ℝ} {a : Fin d→ℝ} (ha : a∈budget d z) (pos : ∀ i, 0<a i)
    (maximum : ∀ b∈budget d z, polyVolume b 1≤polyVolume a 1) (i j : Fin d) : a i=a j := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    cases d with
    | zero => exact congrArg a (Fin.ext (by omega))
    | succ k =>
      by_contra diff
      obtain ⟨w,hw,better⟩ := improve ha pos diff
      exact better.not_ge (maximum w hw)

private theorem candidate {z : ℝ} {a : Fin d→ℝ} (ha : a∈budget d z) (hd : 0<d) (hz : 0<z)
    (maximum : ∀ b∈budget d z, polyVolume b 1≤polyVolume a 1) :
    a=fun _ => z/d := by
  have dpos : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have upper : z≤d := by
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha.1.2 i)
    simpa only [show (∑ i,a i)=z from ha.2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] using sum
  have hb : 0<z/d := div_pos hz dpos
  have b1 : z/d≤1 := (div_le_iff₀ dpos).mpr (by simpa using upper)
  have uniform : (fun _ : Fin d => z/d)∈budget d z := by
    refine ⟨⟨fun _ => hb.le,fun _ => b1⟩,?_⟩
    change (∑ _ : Fin d,z/d)=z
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have positive (i : Fin d) : 0<a i := by
    by_contra! bad
    have h := maximum _ uniform
    rw [polyVolume_zero_of_nonpos bad] at h
    exact (uniform_volume_pos (d := d) hb b1).not_ge h
  funext i
  have sum := ha.2
  change (∑ j,a j)=z at sum
  simp_rw [fun j => maximal_constant ha positive maximum j i] at sum
  apply (eq_div_iff dpos.ne').mpr
  simpa [mul_comm] using sum

/-- The averaging and equality parts of Lemma 3.9, before evaluating the uniform volume. -/
theorem mean_volume {β : Fin d→ℝ} (hd : 0<d) (hβ : ∀ i, β i≤1) :
    polyVolume β 1≤polyVolume (fun _ : Fin d => mean β) 1 ∧
    (0<mean β → (polyVolume β 1=polyVolume (fun _ : Fin d => mean β) 1 ↔ ∀ i, β i=mean β)) := by
  let z := ∑ i,β i
  have dpos : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have upper : mean β≤1 := by
    apply (div_le_iff₀ dpos).mpr
    simpa [z] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hβ i)
  by_cases bad : ∃ i, β i≤0
  · obtain ⟨i,hi⟩ := bad
    rw [polyVolume_zero_of_nonpos hi]
    refine ⟨polyVolume_nonneg ..,fun pos => ⟨fun eq => ?_,fun all => ?_⟩⟩
    · exact ((uniform_volume_pos (d := d) pos upper).ne' eq.symm).elim
    · exact (hi.not_gt (all i ▸ pos)).elim
  push Not at bad
  have hz : 0<z := Finset.sum_pos (fun i _ => bad i)
    ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  have mem : β∈budget d z := ⟨⟨fun i => (bad i).le,hβ⟩,rfl⟩
  obtain ⟨a,ha,maxi⟩ := (upperSemicontinuous_volume.upperSemicontinuousOn (budget d z)).exists_isMaxOn
    ⟨β,mem⟩ (compact_budget d z)
  have bound : ∀ x∈budget d z, polyVolume x 1≤polyVolume a 1 := fun x hx => maxi hx
  have eq := candidate ha hd hz bound
  have ub := bound β mem
  rw [eq] at ub
  refine ⟨ub,fun _ => ⟨fun tied => ?_,fun all => congrArg (fun f => polyVolume f 1) (funext all)⟩⟩
  have maxβ (x) (hx : x∈budget d z) : polyVolume x 1≤polyVolume β 1 := by
    rw [tied]
    change polyVolume x 1 ≤ polyVolume (fun _ : Fin d => z/d) 1
    simpa only [eq] using bound x hx
  exact congrFun (candidate mem hd hz maxβ)

end
end KKEntropy.Joints
