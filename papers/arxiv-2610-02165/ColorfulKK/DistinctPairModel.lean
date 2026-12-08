import ColorfulKK.CellWeights

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Nonempty I] [Fintype V]

omit [Nonempty I] in
theorem other_nonempty (h : 2≤Fintype.card I) (i : I) : (univ.erase i).Nonempty := by
  apply card_pos.mp
  rw [card_erase_of_mem (mem_univ i),card_univ]; omega

theorem edgeIndices_mass (h : 2≤Fintype.card I) (i j : I) :
    edgeIndices.mass (i,j)=if j=i then 0 else (Fintype.card I:ℝ)⁻¹*((Fintype.card I-1:ℕ):ℝ)⁻¹ := by
  simp only [edgeIndices,joint,indexLaw,uniform_mass,mem_univ,ite_true,card_univ,other,
    uniformOr_hit _ (other_nonempty h i),mem_erase,and_true,card_erase_of_mem (mem_univ i)]
  by_cases eq : j=i <;> simp [eq]

theorem iid2_fst (P Q : Law V) : push (iid2 P Q) Prod.fst=P := joint_fst ..
theorem diag_fst (A : I→Law V) : push (modelDiagonal A) Prod.fst=modelSingle A := by
  rw [modelDiagonal,push_mixture]
  simp only [iid2_fst,modelSingle]

theorem iid2_snd_change (P Q R : Law V) : tv (iid2 P Q) (iid2 P R)=tv Q R := by
  rw [iid2,iid2,tv_common_base,←sum_mul,P.total,one_mul]

theorem iid2_change (P Q : Law V) : tv (iid2 P P) (iid2 Q Q)≤2*tv P Q := by
  have h := tv_triangle (iid2 P P) (iid2 P Q) (iid2 Q Q)
  rw [iid2_snd_change,show tv (iid2 P Q) (iid2 Q Q)=tv P Q from tv_common_kernel P Q (fun _=>Q)] at h
  linarith

theorem diagonal_weight_bounds : 0≤(Fintype.card I:ℝ)⁻¹ ∧ (Fintype.card I:ℝ)⁻¹≤1 :=
  ⟨by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty I))⟩

theorem independent_split (h : 2≤Fintype.card I) (A : I→Law V) :
    iid2 (modelSingle A) (modelSingle A) =
    binaryMix (Fintype.card I:ℝ)⁻¹ (diagonal_weight_bounds (I:=I)).1 (diagonal_weight_bounds (I:=I)).2
      (modelDiagonal A) (modelPair A) := by
  let N : ℝ := Fintype.card I
  have nh : (2:ℝ)≤N := by dsimp [N]; exact_mod_cast h
  have npos : N≠0 := by linarith
  have nminus : N-1≠0 := by linarith
  have coeff : (1-N⁻¹)*(N⁻¹*(N-1)⁻¹)=N⁻¹*N⁻¹ := by field_simp
  apply Law.ext_mass; rintro ⟨x,y⟩
  simp only [iid2,binaryMix,mix,modelDiagonal,modelPair,modelSingle,mixture_mass,indexLaw,uniform_mass,
    mem_univ,ite_true,card_univ,Fintype.sum_prod_type,joint,edgeIndices_mass h]
  change (∑i,N⁻¹*(A i).mass x)*(∑j,N⁻¹*(A j).mass y)=N⁻¹*(∑i,N⁻¹*((A i).mass x*(A i).mass y))+
    (1-N⁻¹)*(∑i,∑j,(if j=i then 0 else N⁻¹*((Fintype.card I-1:ℕ):ℝ)⁻¹)*((A i).mass x*(A j).mass y))
  rw [sum_mul,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [mul_sum,mul_sum]
  have extract := sum_erase_add (univ : Finset I) (fun j=>(N⁻¹*(A i).mass x)*(N⁻¹*(A j).mass y)) (mem_univ i)
  rw [←extract,add_comm]
  congr 1
  · ring
  · rw [←sum_erase_add _ _ (mem_univ i)]
    simp only [if_true,zero_mul,mul_zero,add_zero]
    apply sum_congr rfl
    intro j hj
    rw [if_neg (mem_erase.mp hj).1,Nat.cast_sub (by omega),Nat.cast_one]
    change _=(1-N⁻¹)*((N⁻¹*(N-1)⁻¹)*_)
    rw [←mul_assoc (1-N⁻¹),coeff]; ring

end
end ColorfulKK.Stability
