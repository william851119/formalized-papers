import ConvexHoles.EllipticCurve

namespace ConvexHoles
open PowerSeries Finset
open scoped Classical
noncomputable section

private def branch (b : BitField) : Fin 4 := ellipticPoints.symm (0,b)

private theorem coordinates_branch (b : BitField) :
    ellipticX (branch b)=PowerSeries.X ∧
    ellipticY (branch b)=artinSchreierRoot ((PowerSeries.X:FormalBits)^3+PowerSeries.X)+PowerSeries.C b := by
  simp [branch,ellipticX,ellipticY]

private theorem row_zero (i : Fin 4) : ellipticRows 0 i=1 := by simp [ellipticRows,ellipticBasis]
private theorem row_x (i : Fin 4) (h : ℕ) : ellipticRows (2*h+1) i=(ellipticX i)^(h+1) := by
  have nz : 2*h+1≠0 := by omega
  rw [ellipticRows,if_neg nz,show 2*h+1+1=2*(h+1) by omega,elliptic_even]
private theorem row_y (i : Fin 4) (h : ℕ) : ellipticRows (2*h+2) i=(ellipticX i)^h*ellipticY i := by
  have nz : 2*h+2≠0 := by omega
  rw [ellipticRows,if_neg nz,show 2*h+2+1=2*h+3 by omega,elliptic_odd]

private theorem index_cases (j : ℕ) : j=0 ∨ (∃ h,j=2*h+1) ∨ (∃ h,j=2*h+2) := by
  by_cases z : j=0
  · exact Or.inl z
  · by_cases even : j%2=0
    · exact Or.inr (Or.inr ⟨(j-2)/2,by omega⟩)
    · exact Or.inr (Or.inl ⟨j/2,by omega⟩)

private theorem diff_coeff (j n : ℕ) :
    coeff n (ellipticRows j (branch 1)-ellipticRows j (branch 0)) =
      if j=2*n+2 then 1 else 0 := by
  rcases index_cases j with rfl|⟨u,rfl⟩|⟨u,rfl⟩
  · simp [row_zero]
  · rw [row_x,row_x,(coordinates_branch 0).1,(coordinates_branch 1).1,sub_self,map_zero,if_neg (by omega)]
  · rw [row_y,row_y,(coordinates_branch 0).1,(coordinates_branch 1).1,
      (coordinates_branch 0).2,(coordinates_branch 1).2,←mul_sub]
    simp only [map_one,map_zero,add_zero,add_sub_cancel_left,mul_one,coeff_X_pow]
    by_cases e : n=u <;> simp [e] <;> omega

private theorem pure_coeff (n j : ℕ) (h0 : j=0 ∨ ∃ u,j=2*u+1) :
    coeff n (ellipticRows j (branch 0)) = if j=(if n=0 then 0 else 2*n-1) then 1 else 0 := by
  rcases h0 with rfl|⟨u,rfl⟩
  · rw [row_zero,coeff_one]; split_ifs <;> simp_all <;> omega
  · rw [row_x,(coordinates_branch 0).1,coeff_X_pow]; split_ifs <;> simp_all <;> omega

/-- Over x=0 the two rational branches differ by one in y. Their
difference recovers the y-coefficients, after which the x-coefficients
are read directly. This separates every full m-digit block. -/
theorem elliptic_jet_independent (m : ℕ) :
    LinearIndependent BitField (fun j : Fin m => (fun i : Fin 4 => jet m (ellipticRows j.val i))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c zero j
  have obs (p : Fin 4) :
      (∑ l : Fin m, c l • jet m (ellipticRows l.val p)) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using congrFun zero p
  have read (p : Fin 4) (n : Fin m) :
      (∑ l : Fin m, c l * coeff n.val (ellipticRows l.val p)) = 0 := by
    have eq := congrFun (congrArg (jetCoefficients m) (obs p)) n
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,jetCoefficients_apply,
        smul_eq_mul,map_zero,Pi.zero_apply] using eq
  have diff (n : Fin m) : ∑ l : Fin m, c l * (if l.val=2*n.val+2 then 1 else 0)=0 := by
    simp_rw [←diff_coeff,map_sub,mul_sub,Finset.sum_sub_distrib,read,sub_zero]
  have vanish (l : Fin m) (n : ℕ) (e : l.val=2*n+2) : c l=0 := by
    have eq := diff (⟨n,by omega⟩ : Fin m)
    change (∑ v : Fin m, c v * (if v.val=2*n+2 then 1 else 0))=0 at eq
    simpa only [←e,Fin.val_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,if_true] using eq
  rcases index_cases j.val with z|⟨u,z⟩|⟨u,z⟩
  · let n : Fin m := ⟨0,by omega⟩
    have eq := read (branch 0) n
    rw [Finset.sum_eq_single j] at eq
    · simpa [n,z,row_zero] using eq
    · intro v _ ne
      rcases index_cases v.val with hv|hv|⟨u,hu⟩
      · exact False.elim (ne (Fin.ext (hv.trans z.symm)))
      · rw [pure_coeff _ _ (Or.inr hv)]; simp [n,show v.val≠0 from fun h => ne (Fin.ext (h.trans z.symm))]
      · simp [vanish v u hu]
    · simp
  · let n : Fin m := ⟨u+1,by omega⟩
    have eq := read (branch 0) n
    rw [Finset.sum_eq_single j] at eq
    · rw [pure_coeff _ _ (Or.inr ⟨u,z⟩)] at eq
      simpa [n,show j.val=2*(u+1)-1 by omega] using eq
    · intro v _ ne
      rcases index_cases v.val with hv|hv|⟨w,hw⟩
      · rw [pure_coeff _ _ (Or.inl hv)]; simp [n,hv,show 0≠2*(u+1)-1 by omega]
      · rw [pure_coeff _ _ (Or.inr hv)]; simp [n,show v.val≠2*(u+1)-1 from fun h => ne (Fin.ext (by omega))]
      · simp [vanish v w hw]
    · simp
  · exact vanish j u z

end
end ConvexHoles
