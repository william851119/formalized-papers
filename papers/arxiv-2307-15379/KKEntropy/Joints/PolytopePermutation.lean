import KKEntropy.Joints.PolytopeMaximum

namespace KKEntropy.Joints
open MeasureTheory Set
noncomputable section
variable {d : ℕ}

theorem volume_permute (β : Fin d→ℝ) (e : Equiv.Perm (Fin d)) :
    polyVolume (β ∘ e) 1=polyVolume β 1 := by
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e
  have h (a : Fin d→ℝ) (i : Fin d) : f a (e i)=a i :=
    MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ) a i
  have pre : f ⁻¹' S β 1=S (β ∘ e) 1 := by
    ext a
    have eq : (∑ j, f a j)=(∑ i, a i) := by rw [←Equiv.sum_comp e (f a)]; simp only [h]
    change ((∀ j, 0≤f a j) ∧ (∑ j,f a j)≤1 ∧ ∀ j, f a j+β j*((∑ l,f a l)-f a j)≤β j) ↔ _
    rw [eq]
    constructor
    · rintro ⟨nonneg,total,facets⟩
      exact ⟨fun i => by simpa only [h] using nonneg (e i),total,
        fun i => by simpa only [h,Function.comp_apply] using facets (e i)⟩
    · rintro ⟨nonneg,total,facets⟩
      refine ⟨?_,total,?_⟩
      · intro j
        obtain ⟨i,rfl⟩ := e.surjective j
        simpa only [h] using nonneg i
      · intro j
        obtain ⟨i,rfl⟩ := e.surjective j
        simpa only [h,Function.comp_apply] using facets i
  unfold polyVolume
  rw [measureReal_def,measureReal_def,←pre]
  rw [(volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) e).measure_preimage
    (isClosed_S β 1).measurableSet.nullMeasurableSet]

theorem uniform_volume_pos {b : ℝ} (hb : 0<b) (h1 : b≤1) :
    0<polyVolume (fun _ : Fin d => b) 1 := by
  let ε := b/((d:ℝ)+1)
  have ep : 0<ε := by dsimp [ε]; positivity
  have cap : d*ε≤b := by
    dsimp [ε]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  let box := Icc (0 : Fin d → ℝ) (fun _ => ε)
  have monot : box⊆S (fun _ : Fin d => b) 1 := by
    intro a ha
    have asmall : (∑ i, a i)≤d*ε := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha.2 i))
    refine ⟨ha.1,(asmall.trans cap).trans h1,fun i => ?_⟩
    have tail : 0≤(∑ j,a j)-a i := sub_nonneg.mpr (Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i))
    linarith [mul_le_mul_of_nonneg_right h1 tail]
  have boxpos : 0<volume.real box := by
    change 0<(volume (Icc (0:Fin d→ℝ) (fun _ => ε))).toReal
    rw [Real.volume_Icc_pi]
    simp [ep.le,ep]
  exact boxpos.trans_le (measureReal_mono monot (volume_S_ne_top _ _))

/-- Choose a permutation with two prescribed first coordinates. -/
theorem order_pair {k : ℕ} (i j : Fin (k+2)) (diff : i≠j) :
    ∃ e : Equiv.Perm (Fin (k+2)), e 0=i ∧ e (Fin.succ 0)=j := by
  let a : Equiv.Perm (Fin (k+2)) := Equiv.swap 0 i
  have first : a 0=i := Equiv.swap_apply_left ..
  let v := a.symm j
  have z : (0:Fin (k+2))≠v := by
    intro eq
    have h := congrArg a eq
    change a 0 = a (a.symm j) at h
    exact diff (by simpa only [first,Equiv.apply_symm_apply] using h)
  let e := (Equiv.swap (Fin.succ 0) v).trans a
  refine ⟨e,?_,?_⟩
  · change a (Equiv.swap (Fin.succ 0) v 0)=i
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm z,first]
  · change a (Equiv.swap (Fin.succ 0) v (Fin.succ 0))=j
    simp [v]

end
end KKEntropy.Joints
