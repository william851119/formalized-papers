import ColorfulKK.ColorConstantLower

namespace ColorfulKK.ColorSizes
open Finset Filter Real
open scoped Classical Topology
noncomputable section

def equalShares : Fin 3→ℝ := fun _=>1/3
theorem valid_equal : validShares equalShares := by
  constructor
  · intro i; norm_num [equalShares]
  · norm_num [Fin.sum_univ_three,equalShares]

private theorem sharp_value (k : ℕ) :
    sqrt 2*normalization equalShares (6*k^2)=4*(k:ℝ)^3 := by
  let m := 6*k^2
  have pos : 0≤normalization equalShares m := mul_nonneg (sqrt_nonneg _) (rpow_nonneg (Nat.cast_nonneg m) _)
  have sq : (normalization equalShares m)^2=(∏i,equalShares i)*(m:ℝ)^3 := by
    rw [normalization,mul_pow,sq_sqrt (prod_nonneg (fun i _=>(valid_equal.1 i).le)),
      ←rpow_natCast,←rpow_mul (Nat.cast_nonneg m)]
    norm_num
  rw [Fin.prod_univ_three] at sq
  dsimp [equalShares,m] at sq
  push_cast at sq
  have he : (sqrt 2*normalization equalShares m)^2=(4*(k:ℝ)^3)^2 := by
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤2),sq]; ring
  exact (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) pos) (by positivity)).mp he

theorem question7_1_equal : bestColorConstant equalShares=sqrt 2 := by
  refine le_antisymm (question7_1_bounds valid_equal).2 (le_csInf ⟨_,sqrt_two_admissible valid_equal⟩ ?_)
  intro C adm
  by_contra! bad
  let ε := (sqrt 2-C)/2
  have ep : 0<ε := by dsimp [ε]; linarith
  obtain ⟨N,cap⟩ := eventually_atTop.mp (adm ε ep)
  let k := N+1
  have kp : 0<k := Nat.succ_pos _
  have large : N≤6*k^2 := by dsimp [k]; nlinarith
  let G : Graph ((ZMod 2×ZMod 2)×Fin k) 3 := Clique.blowup (FieldPlane.graph (ZMod 2)) k
  have counts := three_color_sharp k
  have budget (i : Fin 3) : ((G.colorEdges i).card:ℝ)≤equalShares i*(6*k^2:ℕ) := by
    have edges : (G.colorEdges i).card=2*k^2 := counts.1 i
    rw [edges]; push_cast; dsimp [equalShares]; linarith
  have bound := cap _ large _ G budget
  have tri : (G.cliques 3).card=4*k^3 := counts.2
  rw [tri] at bound
  push_cast at bound
  have pos : 0<normalization equalShares (6*k^2) := by
    apply mul_pos (sqrt_pos.mpr (prod_pos (fun i _=>valid_equal.1 i)))
    apply rpow_pos_of_pos
    exact_mod_cast (Nat.mul_pos (by decide : 0<6) (Nat.pow_pos kp))
  rw [←sharp_value] at bound
  exact (not_lt_of_ge ((mul_le_mul_iff_left₀ pos).mp bound)) (by dsimp [ε]; linarith)

end
end ColorfulKK.ColorSizes
