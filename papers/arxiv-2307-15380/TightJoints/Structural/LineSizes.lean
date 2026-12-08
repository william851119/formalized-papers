import TightJoints.Structural.Tight

namespace TightJoints.Structural
open KKEntropy.Joints CliquePowers Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ} {C : Configuration K P L d}

private theorem falling_reversed (M : ℝ) (d : ℕ) :
    falling M d=∏ j : Fin d,(M-d+1+(j.val:ℝ)) := by
  rw [falling,Fin.prod_univ_eq_prod_range (fun j : ℕ => M-d+1+j) d,
    ←Finset.prod_range_reflect (fun j : ℕ => M-d+1+j) d]
  apply prod_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [Nat.cast_sub (by omega : i≤d-1),Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
  ring

theorem tight_uniform_volume {M : ℝ} (tight : Tight C M) :
    polyVolume (fun _ : Fin d => (M-d+1)⁻¹) 1=((Fintype.card P:ℝ)*(d.factorial:ℝ))⁻¹ := by
  have one : 1≤M-d+1 := by linarith [tight.range]
  have pos : 0<M-d+1 := by linarith
  rw [uniform_volume (inv_pos.mpr pos) ((inv_le_one₀ pos).mpr one)]
  simp only [inv_inv,prod_inv_distrib,←falling_reversed, tight.points,realChoose,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d) : (d.factorial:ℝ)≠0)]

/-- Every local volume comparison is an equality. Its uniqueness statement
forces every parameter, at every joint, to coincide with the global mean. -/
theorem Tight.equal_parameters {M : ℝ} (tight : Tight C M) (hd : 0<d) :
    ∃ z : P→ℝ, (∀p,0<z p) ∧ ∀p i,C.beta z p i=(M-d+1)⁻¹ := by
  classical
  haveI : Nonempty P := Fintype.card_pos_iff.mp tight.points_pos
  have jp : (Fintype.card P:ℝ)≠0 := Nat.cast_ne_zero.mpr tight.points_pos.ne'
  let b := (M-d+1)⁻¹
  have bp : 0<b := inv_pos.mpr (by linarith [tight.range])
  obtain ⟨z,pos,havg⟩ := C.exists_balanced_beta (tight.critical hd) (tight.used hd)
  have avg (p : P) : mean (C.beta z p)=b := by
    rw [mean,havg p]
    dsimp [b]
    rw [←tight.ratio hd]
    simp [div_eq_mul_inv,mul_comm,mul_assoc]
  have cap (p : P) (i : Fin d) : C.beta z p i≤1 := by
    apply sub_le_self
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pos p).le) (C.sum_weight_pos z pos p i).le
  let V := polyVolume (fun _ : Fin d => b) 1
  have up (p : P) : polyVolume (C.beta z p) 1≤V := by
    simpa only [avg] using (mean_volume hd (cap p)).1
  have sat : (Fintype.card P:ℝ)*V=1/(d.factorial:ℝ) := by
    dsimp only [V,b]
    rw [tight_uniform_volume tight]
    field_simp
  have slack : (∑p,(V-polyVolume (C.beta z p) 1))=0 := by
    apply le_antisymm _ (sum_nonneg (fun p _ => sub_nonneg.mpr (up p)))
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sat]
    exact sub_nonpos.mpr (C.volume_sum_lower z pos)
  refine ⟨z,pos,fun p => ?_⟩
  have eq := (sum_eq_zero_iff_of_nonneg (fun q _ => sub_nonneg.mpr (up q))).mp slack p (mem_univ _)
  have m := ((mean_volume hd (cap p)).2 ((avg p) ▸ bp)).mp
  simpa only [avg] using m (by simpa only [avg] using (sub_eq_zero.mp eq).symm)

omit [Fintype L] in
/-- Along a marked line the parameters sum to one. -/
private theorem column_total (z : P→ℝ) (pos : ∀p,0<z p) (l : L)
    (live : (C.linePoints l).Nonempty) :
    (∑ p∈C.linePoints l, (1-(C.lineWeight l:ℝ)*z p/(∑ q∈C.linePoints l,z q)))=1 := by
  have nz : 0<(∑q∈C.linePoints l,z q) := sum_pos (fun p _ => pos p) live
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,←sum_div,←mul_sum,mul_div_cancel_right₀ _ nz.ne']
  rw [Configuration.lineWeight,Nat.cast_sub (by simpa using live.card_pos)]
  simp

/-- Every marked line has exactly M−d+1 joints. -/
theorem Tight.line_size {M : ℝ} (tight : Tight C M) (hd : 0<d) (l : L) :
    ((C.linePoints l).card:ℝ)=M-d+1 := by
  obtain ⟨z,pos,row⟩ := tight.equal_parameters hd
  have live := (C.linePoints_nonempty_iff l).mpr (tight.used hd ▸ mem_univ _)
  have col (p : P) (h : p∈C.linePoints l) :
      1-(C.lineWeight l:ℝ)*z p/(∑q∈C.linePoints l,z q) = (M-d+1)⁻¹ := by
    obtain ⟨i,rfl⟩ := (C.mem_star ..).mp ((C.mem_linePoints ..).mp h)
    exact row p i
  have total := column_total z pos l live
  rw [sum_congr rfl col,sum_const,nsmul_eq_mul,←div_eq_mul_inv,div_eq_one_iff_eq (by linarith [tight.range])] at total
  exact total

/-- Lemma 4.3. The parameter is a positive integer, all line sizes are fixed,
and the marked incidence hypergraph is connected. -/
theorem lemma4_3 {M : ℝ} (tight : Tight C M) (hd : 0<d) :
    (∃ m : ℕ,0<m ∧ M=m) ∧ (∀l,((C.linePoints l).card:ℝ)=M-d+1) ∧
    ∀ S : Finset P,S.Nonempty → S≠univ → ∃ l,l∈C.linesOn S ∧ l∈C.linesOn Sᶜ := by
  haveI : Nonempty L := Fintype.card_pos_iff.mp (tight.lines_pos hd)
  let l := Classical.arbitrary L
  have eq := tight.line_size hd l
  refine ⟨⟨(C.linePoints l).card+(d-1),?_,?_⟩,tight.line_size hd,tight.connected hd⟩
  · have ne := (C.linePoints_nonempty_iff l).mpr (tight.used hd ▸ mem_univ _)
    have := ne.card_pos
    omega
  · rw [Nat.cast_add,Nat.cast_sub hd,Nat.cast_one]
    linarith

end
end TightJoints.Structural
