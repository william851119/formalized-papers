import ColorfulKK.WedgeEvents

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Nonempty I] [Fintype V] [DecidableEq V] {r : ℕ}
variable (H : Graph I r)

def wedgeCount (r : ℕ) := (r-1)^2 * (r*(r-2)) * ((r-1)*(r-2))

theorem wedgeCount_pos (hr : 3 ≤ r) : 0 < wedgeCount r := by
  unfold wedgeCount
  have a : 0 < r-1 := by omega
  have b : 0 < r-2 := by omega
  have c : 0 < r := by omega
  positivity

theorem wedgeCount_le (r : ℕ) : wedgeCount r ≤ r^6 := by
  unfold wedgeCount
  have a := Nat.sub_le r 1
  have b := Nat.sub_le r 2
  calc
    _ ≤ r^2 * (r*r) * (r*r) := by gcongr
    _ = _ := by ring

def Wedge (i j k : I) := i ≠ j ∧ i ≠ k ∧ H.color i j ≠ H.color i k

theorem differentIndices_mass (hr : 3 ≤ r) (size : Fintype.card I=(r-1)^2)
    (complete : H.Complete) (degree : ∀ i c, (H.neighbors i c).card=r-2) (i j k : I) :
    (differentIndices H).mass ((i,j),k) = if Wedge H i j k then (wedgeCount r : ℝ)⁻¹ else 0 := by
  have one : 1 < Fintype.card I := by
    rw [size]
    have : 2 ≤ r-1 := by omega
    nlinarith
  have full : (univ.erase i).Nonempty := card_pos.mp (by simp; omega)
  by_cases ij : i=j
  · subst j
    simp [differentIndices,edgeIndices,other,uniformOr_hit _ full,joint,Wedge]
  · obtain ⟨ct,_,diff⟩ := class_sizes H size hr complete degree ij
    have many : (differentThird H i j).Nonempty := card_pos.mp
      (by rw [diff]; exact Nat.mul_pos (by omega) (by omega))
    have mem : k ∈ differentThird H i j ↔ Wedge H i j k := by
      simp [differentThird,allowedThird,Wedge,ij,eq_comm]
      tauto
    have ji : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm ij,mem_univ _⟩
    simp only [differentIndices,joint,edgeIndices,indexLaw,other,uniformOr_hit _ full,
      uniformOr_hit _ many,uniform_mass,mem_univ,if_true,ji,mem,card_univ,size,ct,diff]
    split_ifs
    · simp [wedgeCount,mul_comm,mul_left_comm]
    · simp

theorem lemma6_35 (G : Graph V r) (P : Law (G.Sample 3)) (A : I → Law V)
    (hr : 3 ≤ r) (size : Fintype.card I=(r-1)^2) (complete : H.Complete)
    (degree : ∀ i c, (H.neighbors i c).card=r-2) {D B : ℝ}
    (close : tv (triangleLaw G P) (differentTriple H A) ≤ D)
    (errors : ∀ i j, i ≠ j → wrongColor G H A i j ≤ B) (small : (wedgeCount r : ℝ)*D + 3*B < 1) :
    ∀ i j k, Wedge H i j k → H.Rainbow i j k := by
  intro i j k w
  obtain ⟨ij,ik,cols⟩ := w
  have jk : j ≠ k := fun eq => cols (congrArg (H.color i) eq)
  by_contra bad
  let E := badTriple G
  let Q := iid3 (A i) (A j) (A k)
  have possible := bad_component G H A ij ik jk bad
  have first : prob (differentTriple H A) E ≤ D := by
    have e := (tv_event_max (triangleLaw G P) (differentTriple H A)).1 (univ.filter E)
    change |prob (triangleLaw G P) E - prob (differentTriple H A) E| ≤ _ at e
    rw [show prob (triangleLaw G P) E = 0 from prob_bad_zero G P,zero_sub,abs_neg,
      abs_of_nonneg (prob_nonneg ..)] at e
    exact e.trans close
  have part := prob_component (differentIndices H) (fun t => iid3 (A t.1.1) (A t.1.2) (A t.2)) E ((i,j),k)
  rw [differentIndices_mass H hr size complete degree,if_pos (show Wedge H i j k from ⟨ij,ik,cols⟩)] at part
  have bound : (wedgeCount r : ℝ)⁻¹ * prob Q E ≤ D := part.trans first
  have pos : 0 < (wedgeCount r : ℝ) := Nat.cast_pos.mpr (wedgeCount_pos hr)
  have cap : prob Q E ≤ D * wedgeCount r := (div_le_iff₀ pos).mp (by simpa [div_eq_inv_mul] using bound)
  change 1 ≤ prob Q E + _ + _ + _ at possible
  linarith [errors i j ij,errors i k ik,errors j k jk]

/-- Once all wedges are rainbow, the wedge sampler is precisely the
uniform distribution on ordered rainbow triangles of the quotient graph. -/
theorem uniform_rainbow_indices (hr : 3 ≤ r) (size : Fintype.card I=(r-1)^2) (complete : H.Complete)
    (degree : ∀ i c, (H.neighbors i c).card=r-2) (valid : ∀ i j k, Wedge H i j k → H.Rainbow i j k) :
    let S := univ.filter (fun z : (I×I)×I => H.Rainbow z.1.1 z.1.2 z.2)
    ∃ h : S.Nonempty, differentIndices H = uniform S h := by
  intro S
  have eq (i j k : I) : Wedge H i j k ↔ H.Rainbow i j k :=
    ⟨valid i j k,fun rb => ⟨rb.1,rb.2.1,rb.2.2.2.2.2.2.1⟩⟩
  have form (z : (I×I)×I) : (differentIndices H).mass z =
      if z ∈ S then (wedgeCount r : ℝ)⁻¹ else 0 := by
    rcases z with ⟨⟨i,j⟩,k⟩
    simp only [differentIndices_mass H hr size complete degree,eq,S,mem_filter,mem_univ,true_and]
  have total := (differentIndices H).total
  simp only [form,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul] at total
  have c : 0<(wedgeCount r : ℝ) := Nat.cast_pos.mpr (wedgeCount_pos hr)
  have count : (S.card : ℝ)=wedgeCount r := by
    have h : (S.card : ℝ)/wedgeCount r=1 := by simpa [div_eq_mul_inv] using total
    simpa using (div_eq_iff c.ne').mp h
  have hit := card_pos.mp (show 0<S.card from Nat.cast_pos.mp (count ▸ c))
  refine ⟨hit,Law.ext_mass (fun z => ?_)⟩
  rw [form,uniform_mass,count]

end
end ColorfulKK.Stability
