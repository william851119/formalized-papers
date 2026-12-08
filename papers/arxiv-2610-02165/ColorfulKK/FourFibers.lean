import ColorfulKK.FourDirections

namespace ColorfulKK.FieldPlane
open Finset
open scoped Classical
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

private def firsts := (univ : Finset K) \ {0,1}
private def seconds (x : K) := (univ : Finset K) \ {1-x,-x,0,1}

private theorem mem_first {x : K} : x∈firsts K ↔ x≠0 ∧ x≠1 := by simp [firsts]
private theorem mem_second {x y : K} : y∈seconds K x ↔ y≠0 ∧ y≠1 ∧ x+y≠0 ∧ x+y≠1 := by
  simp only [seconds,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or]
  have hz : y= -x ↔ x+y=0 := ⟨fun e=>by rw [e]; ring,fun e=>by linear_combination e⟩
  have ho : y=1-x ↔ x+y=1 := ⟨fun e=>by rw [e]; ring,fun e=>by linear_combination e⟩
  tauto

private def fiberEquiv : {p : Pt K // Allowed p} ≃ Σ x : ↥(firsts K),↥(seconds K x.val) where
  toFun z := ⟨⟨z.val.1,(mem_first K).mpr ⟨z.prop.1,z.prop.2.1⟩⟩,
    ⟨z.val.2,(mem_second K).mpr z.prop.2.2⟩⟩
  invFun z := ⟨(z.1.val,z.2.val),⟨((mem_first K).mp z.1.prop).1,((mem_first K).mp z.1.prop).2,
    (mem_second K).mp z.2.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem size_first : (firsts K).card=Fintype.card K-2 := by
  rw [firsts,card_sdiff_of_subset (subset_univ _),card_univ,card_pair zero_ne_one]

private theorem size_second (x : K) (hx : x∈firsts K) :
    (seconds K x).card=if x= -1 then Fintype.card K-3 else Fintype.card K-4 := by
  obtain ⟨xz,xo⟩ := (mem_first K).mp hx
  have bad0 : 1-x≠0 := sub_ne_zero.mpr (Ne.symm xo)
  have bad1 : 1-x≠1 := by intro h; apply xz; linear_combination -h
  have bad2 : 1-x≠ -x := by intro h; exact one_ne_zero (by linear_combination h : (1:K)=0)
  rw [seconds,card_sdiff_of_subset (subset_univ _),card_univ,card_insert_of_notMem (by simp [bad0,bad1,bad2])]
  by_cases m : x= -1
  · simp [m,card_pair zero_ne_one]
  · have nx : -x≠1 := by intro h; apply m; linear_combination -h
    simp [m,card_insert_of_notMem,nx,xz,card_pair zero_ne_one]

theorem allowed_count : Fintype.card {p : Pt K // Allowed p} =
    if (-1:K)=1 then (Fintype.card K-2)*(Fintype.card K-4) else (Fintype.card K-3)^2 := by
  rw [Fintype.card_congr (fiberEquiv K),Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [Finset.sum_coe_sort (firsts K) (fun x=>(seconds K x).card)]
  by_cases two : (-1:K)=1
  · rw [if_pos two]
    calc
      _ = ∑_x∈firsts K,(Fintype.card K-4) := sum_congr rfl (fun x hx=>by
        rw [size_second K x hx,if_neg (by simpa only [two] using ((mem_first K).mp hx).2)])
      _ = _ := by simp [size_first]
  · rw [if_neg two]
    have mem : (-1:K)∈firsts K := (mem_first K).mpr ⟨neg_ne_zero.mpr one_ne_zero,two⟩
    rw [←sum_erase_add _ _ mem,size_second K _ mem,if_pos rfl]
    have remaining : ∑x∈(firsts K).erase (-1), (seconds K x).card=
        ((firsts K).erase (-1)).card*(Fintype.card K-4) := sum_const_nat (fun x hx=>by
          rw [size_second K _ (mem_erase.mp hx).2,if_neg (mem_erase.mp hx).1])
    rw [remaining,card_erase_of_mem mem,size_first]
    generalize Fintype.card K=q
    by_cases small : q≤3
    · have a : q-3=0 := by omega
      have b : q-4=0 := by omega
      simp [a,b]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤q by omega)
      rw [show 4+j-2-1=j+1 by omega,show 4+j-4=j by omega,show 4+j-3=j+1 by omega]
      ring

end
end ColorfulKK.FieldPlane
