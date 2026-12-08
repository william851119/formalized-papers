import ColorfulKK.WedgeEvents

namespace ColorfulKK.Triangle
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real Stability
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

theorem last_triple : push (extension G P 2) (tripleView G) = triangleLaw G P := by
  have h := congrArg (fun R => push R (fun z => (z.1.1,z.2)))
    (resample_pair P (look G 2) (G.vertex 2))
  unfold tripleView triangleLaw extension
  simpa [push_comp,Function.comp_def,look,rest,Graph.pair] using h

theorem tail_split_triples :
    push (tailMix G P) (tripleView G) =
      binaryMix ((tailWeights G P).mass 1) ((tailWeights G P).nonneg 1)
        ((tailWeights G P).mass_le_one 1) (triangleLaw G P) (push (extension G P 1) (tripleView G)) := by
  have total := (tailWeights G P).total
  rw [Fin.sum_univ_two] at total
  rw [←last_triple G P,tailMix,push_mixture]
  apply Law.ext_mass
  intro x
  simp only [mixture_mass,Fin.sum_univ_two,binaryMix,mix,tailExtension]
  have a : 1-(tailWeights G P).mass 1=(tailWeights G P).mass 0 := by linarith
  rw [a,add_comm]; rfl

/-- Normalizing the last two mixture weights preserves their absolute
error since the discarded weight is at most one half. -/
theorem tail_weight_error (hr : 3 ≤ r) (sym : G.Symmetric P) (small : slack G P ≤ 1/64) :
    |(tailWeights G P).mass 1 - ((r:ℝ)-1)/r| ≤ 16*slack G P ∧
      1/3 ≤ (tailWeights G P).mass 1 := by
  let w := (tailWeights G P).mass 1
  let a := (fullWeights G P).mass 0
  let b := (fullWeights G P).mass 2
  let q := ((r:ℝ)-1)/r
  let a₀ := 1/((r:ℝ)-1)^2
  let b₀ := ((r:ℝ)-2)/((r:ℝ)-1)
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r:ℝ) := by linarith
  have up : 0 < (r:ℝ)-1 := by linarith
  have relation : (1-a)*w=b := by
    dsimp [a,w,b]
    simp only [tail_weights,full_weights,Fin.sum_univ_three,Fin.sum_univ_two,tailExtension]
    let z (i : Fin 3) := exp (nats (extension G P i))
    change (1-z 0/(z 0+z 1+z 2))*(z 2/(z 1+z 2))=z 2/(z 0+z 1+z 2)
    have zp i : 0<z i := exp_pos _
    field_simp [show z 0+z 1+z 2≠0 by positivity,show z 1+z 2≠0 by positivity]; ring
  obtain ⟨aerr,_,berr⟩ := lemma6_5c G P hr sym (by linarith)
  change |a-a₀| ≤ _ at aerr
  change |b-b₀| ≤ _ at berr
  have identity : (1-a₀)*q=b₀ := by dsimp [a₀,b₀,q]; field_simp; ring
  have qhi : q ≤ 1 := by apply (div_le_iff₀ rp).mpr; linarith
  have qlo : 2/3 ≤ q := by apply (le_div_iff₀ rp).mpr; linarith
  have base : a₀ ≤ 1/4 := by
    apply (div_le_iff₀ (sq_pos_of_pos up)).mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ (r:ℝ)-3) (by linarith : 0 ≤ (r:ℝ)+1)]
  have denom : 1/2 ≤ 1-a := by linarith [(abs_le.mp aerr).2]
  have err : |(1-a)*(w-q)| ≤ 8*slack G P := by
    have eq : (1-a)*(w-q) = (b-b₀)+(a-a₀)*q := by linarith only [relation,identity]
    rw [eq]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (by linarith : 0≤q)]
    linarith [mul_le_mul_of_nonneg_left qhi (abs_nonneg (a-a₀))]
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤1-a)] at err
  have bound : |w-q| ≤ 16*slack G P := by
    linarith [mul_le_mul_of_nonneg_right denom (abs_nonneg (w-q))]
  exact ⟨bound,by change 1/3 ≤ w; linarith [(abs_le.mp bound).1]⟩

variable {I : Type*} [Fintype I] [Nonempty I] (H : Graph I r) (A : I → Law V)

/-- Lemma 6.34 with explicit losses in the mixture comparison. -/
theorem lemma6_34 (hr : 3 ≤ r) (sym : G.Symmetric P) (small : slack G P ≤ 1/64)
    (size : Fintype.card I = (r-1)^2) (complete : H.Complete) (degree : ∀ i c, (H.neighbors i c).card=r-2)
    {D : ℝ} (all : tv (push (tailMix G P) (tripleView G)) (modelTriple H A false) ≤ D)
    (same : tv (push (extension G P 1) (tripleView G)) (modelTriple H A true) ≤ D) :
    tv (triangleLaw G P) (differentTriple H A) ≤ 6*(D+16*slack G P) := by
  obtain ⟨err,lower⟩ := tail_weight_error G P hr sym small
  have rp : 0<(r:ℝ) := by exact_mod_cast (by omega : 0<r)
  have q0 : 0≤((r:ℝ)-1)/r := div_nonneg (by exact_mod_cast (by omega : (0:ℤ)≤r-1)) rp.le
  have q1 : ((r:ℝ)-1)/r≤1 := (div_le_iff₀ rp).mpr (by linarith)
  rw [tail_split_triples G P,differentTriple_mix H A size hr complete degree _ rfl q0 q1] at all
  have pos : 0 < (tailWeights G P).mass 1 := by linarith
  have comp := corollary6_15 _ _ _ _ pos ((tailWeights G P).mass_le_one 1) q0 q1 same all
  apply comp.trans
  apply (div_le_iff₀ pos).mpr
  have dpos := (tv_nonneg ..).trans same
  have spos : 0 ≤ 16*slack G P := (abs_nonneg _).trans err
  nlinarith [mul_le_mul_of_nonneg_left lower (by linarith : 0≤6*(D+16*slack G P))]

end
end ColorfulKK.Triangle
