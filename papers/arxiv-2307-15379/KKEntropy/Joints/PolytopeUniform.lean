import KKEntropy.Joints.PolytopeUniformChambers
import KKEntropy.Joints.PolytopeUniformSimplex

namespace KKEntropy.Joints
open MeasureTheory Set Finset
open scoped ENNReal Classical
noncomputable section

namespace UniformVolume

private def region (d : ℕ) (u v : ℝ) : Set (Fin d→ℝ) :=
  {x | (∀i,0≤x i) ∧ ∀i,u*(∑j,x j)+v*x i≤1}

private theorem region_closed (d : ℕ) (u v : ℝ) : IsClosed (region d u v) := by
  change IsClosed ({x : Fin d→ℝ | ∀i,0≤x i} ∩ {x | ∀i,u*(∑j,x j)+v*x i≤1})
  simp only [setOf_forall]
  exact (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)).inter
    (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)

private theorem region_symm {d : ℕ} (u v : ℝ) (σ : Equiv.Perm (Fin d)) (x : Fin d→ℝ) :
    x ∘ σ ∈ region d u v ↔ x∈region d u v := by
  simp only [region,mem_setOf_eq,Function.comp_apply,Equiv.sum_comp σ x]
  exact and_congr (σ.surjective.forall (p := fun i => 0≤x i)).symm
    (σ.surjective.forall (p := fun i => u*(∑j,x j)+v*x i≤1)).symm

private theorem region_volume {n : ℕ} (u v : ℝ) (hv : 0≤v)
    (hc : ∀j : Fin (n+1),0<u*((j.val:ℝ)+1)+v) :
    volume (region (n+1) u v) =
      ENNReal.ofReal (∏j : Fin (n+1), (u*((j.val:ℝ)+1)+v)⁻¹) *
        ((Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ≥0∞)*volume (simplex (n+1))) := by
  let c (j : Fin (n+1)) := (u*((j.val:ℝ)+1)+v)⁻¹
  have pos : 0<∏j,c j := prod_pos fun j _ => inv_pos.mpr (hc j)
  have image : (vertices c).toLin' '' simplex (n+1) =
      region (n+1) u v ∩ chamber (Equiv.refl _) := ordered_simplex_image u v hv hc
  rw [chamber_volume _ (region_closed _ _ _).measurableSet (region_symm u v),←image,
    Measure.addHaar_image_linearMap,LinearMap.det_toLin',vertices_det,abs_of_pos pos]
  dsimp only [c]
  ac_rfl

private theorem cube (d : ℕ) : region d 0 1 = Set.Icc 0 1 := by
  ext x
  simp only [region,mem_setOf_eq,zero_mul,one_mul,zero_add]
  rfl

private theorem uniform_region {n : ℕ} {b : ℝ} (hb : 0<b) (h1 : b≤1) :
    S (fun _ : Fin (n+1) => b) 1 = region (n+1) 1 (b⁻¹-1) := by
  ext x
  have pos : 0≤b⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ hb).mpr h1)
  have cond (i : Fin (n+1)) : x i+b*((∑j,x j)-x i) ≤ b ↔
      1*(∑j,x j)+(b⁻¹-1)*x i≤1 := by
    have eq : 1*(∑j,x j)+(b⁻¹-1)*x i = (x i+b*((∑j,x j)-x i))/b := by
      field_simp; ring
    rw [eq,div_le_one hb]
  constructor
  · exact fun hx => ⟨hx.1,fun i => (cond i).mp (hx.2.2 i)⟩
  · intro hx
    refine ⟨hx.1,?_,fun i => (cond i).mpr (hx.2 i)⟩
    linarith only [hx.2 0,mul_nonneg pos (hx.1 0)]

/-- The uniform volume is the product of the heights of the ordered simplex.
The cube chambers cancel the common simplex-volume and permutation factors. -/
theorem uniform_succ {n : ℕ} {b : ℝ} (hb : 0<b) (h1 : b≤1) :
    polyVolume (fun _ : Fin (n+1) => b) 1 = ∏j : Fin (n+1), (b⁻¹+(j.val:ℝ))⁻¹ := by
  have norm := region_volume (n := n) 0 1 zero_le_one (by simp)
  rw [cube,Real.volume_Icc_pi] at norm
  simp at norm
  have hp : 0≤b⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ hb).mpr h1)
  have rewriteCoeff (j : Fin (n+1)) : 1*((j.val:ℝ)+1)+(b⁻¹-1)=b⁻¹+j.val := by ring
  have coeff (j : Fin (n+1)) : 0<1*((j.val:ℝ)+1)+(b⁻¹-1) := by rw [rewriteCoeff]; positivity
  have vol := region_volume 1 _ hp coeff
  simp only [rewriteCoeff,←norm,mul_one] at vol
  rw [polyVolume,measureReal_def,uniform_region hb h1,vol,ENNReal.toReal_ofReal (prod_nonneg fun _ _ => by positivity)]

end UniformVolume

/-- Exact constant-parameter volume from Lemma 3.9 of the companion paper. -/
theorem uniform_volume {d : ℕ} {b : ℝ} (hb : 0<b) (h1 : b≤1) :
    polyVolume (fun _ : Fin d => b) 1 = ∏j : Fin d, (b⁻¹+(j.val:ℝ))⁻¹ := by
  cases d with
  | zero =>
    have eq : S (fun _ : Fin 0 => b) 1=Set.Icc 0 1 := by ext x; simp [S]
    simp [polyVolume,measureReal_def,eq,Real.volume_Icc_pi]
  | succ n => exact UniformVolume.uniform_succ hb h1

end
end KKEntropy.Joints
