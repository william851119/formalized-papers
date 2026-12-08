import KKEntropy.Joints.PolytopeUniform

namespace TightJoints.Structural
open KKEntropy.Joints MeasureTheory Set Finset
noncomputable section

/-- In the constant-parameter polytope, removing the cap near the apex
(1/M,...,1/M) costs positive volume. This is the strict estimate in Lemma 4.4. -/
theorem apex_volume_gap {d : ℕ} (hd : 0<d) {M ε : ℝ} (dim : (d:ℝ)≤M)
    (eps : 0<ε) (small : ε<1) :
    polyVolume (fun _ : Fin d => (M-d+1)⁻¹) ((1-ε)*d/M) <
      polyVolume (fun _ : Fin d => (M-d+1)⁻¹) 1 := by
  let β := (M-d+1)⁻¹
  let r := (1-ε)*d/M
  let a := (1-ε/2)/M
  let b := (1-ε/4)/M
  let box := Set.Icc (fun _ : Fin d => a) (fun _ => b)
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have mp : 0<M := dp.trans_le dim
  have den : 0<M-d+1 := by linarith
  have bp : 0<β := inv_pos.mpr den
  have b1 : β≤1 := (inv_le_one₀ den).mpr (by linarith)
  have ap : 0≤a := div_nonneg (by linarith) mp.le
  have ab : a<b := div_lt_div_of_pos_right (by linarith) mp
  have bt : b≤1/M := div_le_div_of_nonneg_right (by linarith) mp.le
  have r1 : r≤1 := (div_le_one mp).mpr ((mul_le_of_le_one_left dp.le (by linarith)).trans dim)
  have less : r<d*a := by dsimp [r,a]; rw [mul_div_assoc']; apply div_lt_div_of_pos_right _ mp; nlinarith
  have tot (x : Fin d→ℝ) (hx : x∈box) : (d:ℝ)*a≤∑j,x j ∧ (∑j,x j)≤d*b := by
    constructor
    · simpa using sum_le_sum (s := univ) (fun i _ => hx.1 i)
    · simpa using sum_le_sum (s := univ) (fun i _ => hx.2 i)
  have allcoord : (β*d+(1-β))*b ≤ β := by
    have coef : β*d+(1-β)=β*M := by dsimp [β]; field_simp; ring
    rw [coef]
    calc
      _ ≤ (β*M)*(1/M) := mul_le_mul_of_nonneg_left bt (mul_pos bp mp).le
      _ = _ := by field_simp
  have inside : box ⊆ S (fun _ : Fin d => β) 1 := by
    intro x hx
    refine ⟨fun i => ap.trans (hx.1 i),?_,fun i => ?_⟩
    · apply (tot x hx).2.trans
      calc
        _ ≤ (d:ℝ)*(1/M) := mul_le_mul_of_nonneg_left bt dp.le
        _ ≤ 1 := by rw [mul_one_div,div_le_one mp]; exact dim
    · calc
        _ = β*(∑j,x j)+(1-β)*(x i) := by ring
        _ ≤ β*(d*b)+(1-β)*b := add_le_add (mul_le_mul_of_nonneg_left (tot x hx).2 bp.le)
            (mul_le_mul_of_nonneg_left (hx.2 i) (sub_nonneg.mpr b1))
        _ = (β*d+(1-β))*b := by ring
        _ ≤ β := allcoord
  have dis : Disjoint (S (fun _ : Fin d => β) r) box := Set.disjoint_left.mpr
    fun x hS hx => (lt_of_lt_of_le less (tot x hx).1).not_ge hS.2.1
  have sub : S (fun _ : Fin d => β) r ∪ box ⊆ S (fun _ : Fin d => β) 1 :=
    Set.union_subset (fun _ h => ⟨h.1,h.2.1.trans r1,h.2.2⟩) inside
  have mono := measureReal_mono (μ := volume) sub (volume_S_ne_top _ _)
  rw [measureReal_union dis measurableSet_Icc (volume_S_ne_top _ _) isCompact_Icc.measure_ne_top] at mono
  have pos : 0<volume.real box := by
    change 0<(volume (Set.Icc (fun _ : Fin d => a) (fun _ => b))).toReal
    rw [Real.volume_Icc_pi_toReal (fun _ => ab.le)]
    exact prod_pos fun _ _ => sub_pos.mpr ab
  exact ((lt_add_iff_pos_right _).mpr pos).trans_le mono

end
end TightJoints.Structural
