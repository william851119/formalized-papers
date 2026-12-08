import EntropyTuran.Mixture

namespace ColorfulKK
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Total variation of finite laws (Definition 6.7). -/
def tv (P Q : Law α) := (∑x,|P.mass x-Q.mass x|)/2

theorem tv_nonneg (P Q : Law α) : 0≤tv P Q :=
  div_nonneg (sum_nonneg (fun x _=>abs_nonneg _)) (by norm_num)
@[simp] theorem tv_self (P : Law α) : tv P P=0 := by simp [tv]
@[simp] theorem tv_zero_iff (P Q : Law α) : tv P Q=0 ↔ P=Q := by
  refine ⟨fun zero=>Law.ext_mass (fun x=>?_ ),by rintro rfl; simp⟩
  have sum : ∑a,|P.mass a-Q.mass a|=0 := by unfold tv at zero; linarith
  have eq := (sum_eq_zero_iff_of_nonneg (fun a _=>abs_nonneg (P.mass a-Q.mass a))).mp sum x (mem_univ x)
  exact sub_eq_zero.mp (abs_eq_zero.mp eq)
theorem tv_symm (P Q : Law α) : tv P Q=tv Q P := by simp only [tv,abs_sub_comm (P.mass _) (Q.mass _)]
theorem tv_triangle (P Q R : Law α) : tv P R≤tv P Q+tv Q R := by
  have h := sum_le_sum (s:=(univ : Finset α)) (fun x _=>abs_sub_le (P.mass x) (Q.mass x) (R.mass x))
  rw [sum_add_distrib] at h
  unfold tv; linarith

theorem tv_le_one (P Q : Law α) : tv P Q≤1 := by
  have cap (x : α) : |P.mass x-Q.mass x|≤P.mass x+Q.mass x :=
    abs_le.mpr ⟨by linarith [P.nonneg x],by linarith [Q.nonneg x]⟩
  have total := sum_le_sum (s:=univ) (fun x _=>cap x)
  rw [sum_add_distrib,P.total,Q.total] at total
  unfold tv; linarith

theorem tv_push (P Q : Law α) (f : α→β) : tv (push P f) (push Q f)≤tv P Q := by
  let gap (x : α) := P.mass x-Q.mass x
  have pt (y : β) : |(push P f).mass y-(push Q f).mass y|≤∑x,if f x=y then |gap x| else 0 := by
    have df : (push P f).mass y-(push Q f).mass y=∑x,if f x=y then gap x else 0 := by
      simp only [push_mass,←sum_sub_distrib]
      apply sum_congr rfl; intro x _
      by_cases eq : f x=y <;> simp [eq,gap]
    rw [df]
    refine (Finset.abs_sum_le_sum_abs ..).trans_eq ?_
    apply sum_congr rfl; intro x _
    by_cases eq : f x=y <;> simp [eq]
  have h := sum_le_sum (s:=univ) (fun y _=>pt y)
  rw [sum_comm] at h
  simpa [tv,gap] using div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)

theorem tv_equiv (P Q : Law α) (e : α≃β) : tv (push P e) (push Q e)=tv P Q := by
  refine le_antisymm (tv_push ..) ?_
  have h := tv_push (push P e) (push Q e) e.symm
  have eq (A : Law α) : push A (fun x=>x)=A := Law.ext_mass (fun x=>by simp [push_mass])
  simpa [push_comp,Function.comp_def,eq] using h

def eventMass (P : Law α) (s : Finset α) := ∑x∈s,P.mass x

theorem tv_event_max (P Q : Law α) :
    (∀S : Finset α,|eventMass P S-eventMass Q S|≤tv P Q) ∧
    ∃S : Finset α,eventMass P S-eventMass Q S=tv P Q := by
  let U := univ.filter (fun x=>Q.mass x≤P.mass x)
  let g (x : α) := P.mass x-Q.mass x
  have zero : ∑x,g x=0 := by simp [g,sum_sub_distrib,P.total,Q.total]
  have pos (x : α) (hx : x∈U) : 0≤g x := sub_nonneg.mpr (mem_filter.mp hx).2
  have neg (x : α) (hx : x∉U) : g x≤0 := by simpa [U,g] using le_of_lt (not_le.mp (fun h=>hx (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have split := sum_add_sum_compl U g
  have splitA := sum_add_sum_compl U (fun x=>|g x|)
  have upper : ∑x∈U,|g x|=∑x∈U,g x := sum_congr rfl (fun x hx=>abs_of_nonneg (pos x hx))
  have lower : ∑x∈Uᶜ,|g x|= -(∑x∈Uᶜ,g x) := by
    rw [←sum_neg_distrib]; exact sum_congr rfl (fun x hx=>abs_of_nonpos (neg x (mem_compl.mp hx)))
  rw [upper,lower] at splitA
  rw [zero] at split
  have attain : ∑x∈U,g x = tv P Q := by change _=(∑x,|g x|)/2; linarith
  have cap (S : Finset α) : ∑x∈S,g x≤tv P Q := by
    rw [←attain]
    have a := sum_inter_add_sum_sdiff S U g
    have b := sum_nonpos (s:=S \ U) (fun x hx=>neg x (mem_sdiff.mp hx).2)
    have c := sum_le_sum_of_subset_of_nonneg (show S∩U⊆U from inter_subset_right) (fun x hx _=>pos x hx)
    linarith
  refine ⟨?_,U,?_⟩
  · intro S
    rw [eventMass,eventMass,←sum_sub_distrib]
    apply abs_le.mpr
    have comp := sum_add_sum_compl S g
    rw [zero] at comp
    exact ⟨by linarith [cap Sᶜ],cap S⟩
  · simpa only [eventMass,←sum_sub_distrib] using attain

end
end ColorfulKK
