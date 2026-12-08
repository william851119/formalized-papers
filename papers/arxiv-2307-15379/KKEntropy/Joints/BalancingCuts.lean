import KKEntropy.Joints.Incidence
import KKEntropy.Joints.BalancingLayers

namespace KKEntropy.Joints.Configuration
open Finset Real
open scoped Classical
noncomputable section
variable {F P L : Type*} [Field F] [Fintype P] [Fintype L] {d : ℕ} (C : Configuration F P L d)

/-- The excess of marked points on a line beyond its first point. -/
def lineWeight (l : L) : ℕ := (C.linePoints l).card-1

private def incidentsIn (S : Finset P) (l : L) := (S.filter (fun p => l∈C.star p)).card

omit [Fintype P] in
private theorem column_sum (S : Finset P) : (∑ l,C.incidentsIn S l)=d*S.card := by
  classical
  simp only [incidentsIn,card_filter]
  rw [sum_comm]
  simp [card_image_of_injective _ (C.pick_injective _),Nat.mul_comm]

omit [Fintype P] [Fintype L] in
private theorem touched_pos (S : Finset P) (l : L) : 0<C.incidentsIn S l ↔ l∈C.linesOn S := by
  rw [incidentsIn,card_pos,filter_nonempty_iff,mem_linesOn]

private theorem excess_full (used : C.linesOn univ=univ) :
    (∑ l,C.lineWeight l)+Fintype.card L=d*Fintype.card P := by
  have h (l : L) : C.lineWeight l+1=C.incidentsIn univ l := by
    have pos := (C.touched_pos univ l).mpr (used ▸ mem_univ l)
    change C.incidentsIn univ l - 1 + 1 = _
    omega
  calc
    _ = ∑ l, (C.lineWeight l+1) := by simp [sum_add_distrib]
    _ = _ := by simp [h,C.column_sum]

private theorem inner_le (T : Finset P) :
    (∑ l∈univ.filter (fun l => l∉C.linesOn T), C.lineWeight l)+(C.linesOn Tᶜ).card ≤ d*Tᶜ.card := by
  classical
  have col (l : L) : (if l∉C.linesOn T then C.lineWeight l else 0) +
      (if l∈C.linesOn Tᶜ then 1 else 0) ≤ C.incidentsIn Tᶜ l := by
    by_cases inT : l∈C.linesOn T
    · simp only [inT,not_true_eq_false,if_false,zero_add]
      split
      · rename_i tin
        exact (C.touched_pos _ _).mpr tin
      · omega
    · have same : (Tᶜ.filter fun p => l∈C.star p) = C.linePoints l := by
        ext p
        simp only [mem_filter,mem_compl,mem_linePoints]
        exact ⟨And.right, fun z => ⟨fun pT => inT ((C.mem_linesOn T l).mpr ⟨p,pT,z⟩),z⟩⟩
      have eq : C.lineWeight l=C.incidentsIn Tᶜ l-1 := by rw [lineWeight,incidentsIn,same]
      simp only [inT,not_false_eq_true,if_true,eq]
      split
      · rename_i tin; have := (C.touched_pos _ _).mpr tin; omega
      · omega
  rw [←C.column_sum]
  apply le_trans _ (sum_le_sum (s := univ) (fun l _ => col l))
  rw [sum_add_distrib,←sum_filter,←sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,Nat.mul_one,Nat.cast_id,le_refl]

theorem touched_linePoints (S : Finset P) : Balance.touched C.linePoints S = C.linesOn S := by
  ext l
  simp [Balance.touched]

theorem balancing_total [Nonempty P] (used : C.linesOn univ=univ) :
    (∑ l,(C.lineWeight l:ℝ)) = ((d:ℝ) - (Fintype.card L:ℝ)/Fintype.card P)*Fintype.card P := by
  have hp : (Fintype.card P:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have full := (Nat.cast_inj (R := ℝ)).mpr (C.excess_full used)
  push_cast at full
  rw [sub_mul,div_mul_cancel₀ _ hp]
  linarith

/-- The strict cut inequality follows from density criticality by restricting to
the complementary points with all of their chosen lines. -/
theorem balancing_cuts [Nonempty P] (crit : C.Critical) (used : C.linesOn univ=univ)
    (T : Finset P) (ne : T.Nonempty) (proper : T≠univ) :
    ((d:ℝ) - (Fintype.card L:ℝ)/Fintype.card P)*T.card <
      ∑ l∈Balance.touched C.linePoints T, (C.lineWeight l:ℝ) := by
  classical
  let A := C.linesOn T
  have inside := C.inner_le T
  have full := C.excess_full used
  have split : (∑ l∈univ.filter (fun l => l∉A),C.lineWeight l)+(∑ l∈A,C.lineWeight l) =
      ∑l,C.lineWeight l := by
    simpa only [not_not,filter_mem_eq_inter,univ_inter] using
      (sum_filter_add_sum_filter_not (s := (univ:Finset L)) (p := fun l => l∉A) (f := C.lineWeight))
  have cardP : T.card+Tᶜ.card=Fintype.card P := by simp
  have cv := crit Tᶜ (nonempty_iff_ne_empty.mpr (fun e => proper ((compl_eq_empty_iff T).mp e))) ((compl_ne_univ_iff_nonempty T).mpr ne)
  have natI : (∑ l∈A,C.lineWeight l)+(d*Tᶜ.card) ≥
      (∑ l,C.lineWeight l)+(C.linesOn Tᶜ).card := by dsimp [A] at split ⊢; omega
  have hI := (Nat.cast_le (α := ℝ)).mpr natI
  have hF := (Nat.cast_inj (R := ℝ)).mpr full
  have hP := (Nat.cast_inj (R := ℝ)).mpr cardP
  have hC := (Nat.cast_lt (α := ℝ)).mpr cv
  push_cast at hI hF hP hC
  have pos : 0<(Fintype.card P:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hC' : (Fintype.card L:ℝ)/(Fintype.card P:ℝ)*Tᶜ.card < (C.linesOn Tᶜ).card := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ pos,mul_comm]; exact hC
  rw [C.touched_linePoints]
  change _ < ∑ l∈A,(C.lineWeight l:ℝ)
  have prod := congrArg (fun t : ℝ => ((Fintype.card L:ℝ)/(Fintype.card P:ℝ))*t) hP
  simp only [mul_add,div_mul_cancel₀ _ pos.ne'] at prod
  nlinarith only [hI,hF,hP,hC',prod]

end
end KKEntropy.Joints.Configuration
