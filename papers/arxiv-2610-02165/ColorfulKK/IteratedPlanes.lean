import ColorfulKK.LexTriangles
import ColorfulKK.PlaneSharpness

namespace ColorfulKK.Iterated
open Finset Filter Real
open scoped Classical Topology
noncomputable section
universe u

/-- Depth n in a balanced iterated blowup. -/
def Word (V : Type u) : ℕ→Type u
  | 0 => PUnit
  | n+1 => V×Word V n

instance wordFintype (V : Type u) [Fintype V] : (n : ℕ)→Fintype (Word V n)
  | 0 => PUnit.fintype
  | n+1 => @instFintypeProd V (Word V n) _ (wordFintype V n)

instance wordDecEq (V : Type u) (n : ℕ) : DecidableEq (Word V n) := Classical.decEq _

theorem word_size (V : Type u) [Fintype V] (n : ℕ) : Fintype.card (Word V n)=(Fintype.card V)^n := by
  induction n with
  | zero => simp [Word]
  | succ n ih =>
    change Fintype.card (V×Word V n)=_
    simp [Fintype.card_prod,ih,pow_succ,Nat.mul_comm]

variable {V : Type u} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

def power : (n : ℕ)→Graph (Word V n) r
  | 0 => ⟨fun _ _=>none,fun _ _=>rfl,fun _=>rfl⟩
  | n+1 => G.lexProduct (power n)

theorem count_succ (n : ℕ) : ((power G (n+1)).cliques 3).card =
    (G.cliques 3).card*((Fintype.card V)^n)^3+Fintype.card V*((power G n).cliques 3).card := by
  change ((G.lexProduct (power G n)).cliques 3).card=_
  rw [G.lex_count,word_size]

theorem count_zero : ((power G 0).cliques 3).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro S h
  have sz := ((power G 0).mem_cliques.mp h).1
  have cap := S.card_le_univ
  rw [word_size,pow_zero] at cap
  omega

theorem count_eq (n : ℕ) :
    let v : ℝ := Fintype.card V
    (v^3-v)*((power G n).cliques 3).card = ((G.cliques 3).card:ℝ)*((v^n)^3-v^n) := by
  dsimp only
  induction n with
  | zero => simp [count_zero]
  | succ n ih =>
    rw [count_succ]
    push_cast
    rw [pow_succ]
    linear_combination (Fintype.card V:ℝ)*ih

theorem density_limit (h : 1<Fintype.card V) :
    Tendsto (fun n=>6*(((power G n).cliques 3).card:ℝ)/(Fintype.card (Word V n):ℝ)^3) atTop
      (𝓝 (6*((G.cliques 3).card:ℝ)/((Fintype.card V:ℝ)^3-Fintype.card V))) := by
  let b : ℝ := Fintype.card V
  let t : ℝ := (G.cliques 3).card
  have one : 1<b := by dsimp [b]; exact_mod_cast h
  have pos : 0<b := by linarith
  have den : 0<b^3-b := by nlinarith [sq_nonneg (b-1),mul_pos (by linarith : 0<b-1) (sq_pos_of_pos pos)]
  have sm : b⁻¹^2<1 := by
    nlinarith [inv_lt_one_of_one_lt₀ one,inv_pos.mpr pos,
      mul_pos (inv_pos.mpr pos) (sub_pos.mpr (inv_lt_one_of_one_lt₀ one))]
  have van := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg b⁻¹) sm
  have form (n : ℕ) : 6*(((power G n).cliques 3).card:ℝ)/(Fintype.card (Word V n):ℝ)^3=
      (6*t/(b^3-b))*(1-(b⁻¹^2)^n) := by
    have c := count_eq G n
    change (b^3-b)*_ = t*((b^n)^3-b^n) at c
    rw [word_size,Nat.cast_pow,pow_right_comm (b⁻¹) 2 n,inv_pow]
    change 6*_/ (b^n)^3=_
    have algebra (s t v d : ℝ) (nz : v≠0) (dz : d≠0) (e : d*s=t*(v^3-v)) :
        6*s/v^3=6*t/d*(1-(v⁻¹)^2) := by
      rw [div_eq_iff (pow_ne_zero 3 nz),mul_assoc]
      have ident : (1-(v⁻¹)^2)*v^3=v^3-v := by field_simp
      rw [ident]
      field_simp
      linear_combination e
    exact algebra _ _ _ _ (pow_ne_zero n pos.ne') den.ne' c
  simp_rw [form]
  simpa [b,t] using (tendsto_const_nhds (x:=6*t/(b^3-b))).mul (tendsto_const_nhds (x:=(1:ℝ)) |>.sub van)

/-- The coefficient conjectured in §7.2 is approached by the iterated
blowups of each affine plane, measured per n³/6. -/
theorem plane_limit (h : G.PlaneColoring) :
    Tendsto (fun n=>6*(((power G n).cliques 3).card:ℝ)/(Fintype.card (Word V n):ℝ)^3) atTop
      (𝓝 ((((r:ℝ)-1)*(r-2))/(r^2-2*(r:ℝ)+2))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.colors
  have size : Fintype.card V=(k+2)^2 := by rw [h.points]; congr 1; omega
  have growth : 1<Fintype.card V := by rw [size]; exact one_lt_pow₀ (by omega) (by decide)
  have tri := h.edge_triangle_counts.2
  have diff : (3+k-1)^2-1=k^2+4*k+3 := by
    rw [show 3+k-1=k+2 by omega]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [diff,show 3+k-1=k+2 by omega,show 3+k-2=k+1 by omega] at tri
  have realTri : 6*((G.cliques 3).card:ℝ)=(k+2:ℝ)^2*(k^2+4*k+3)*((k+2)*(k+1)) := by exact_mod_cast tri
  convert density_limit G growth using 2
  rw [realTri,size]
  push_cast
  apply (div_eq_div_iff _ _).mpr
  rotate_left
  · ring_nf; positivity
  · ring_nf; positivity
  ring

end
end ColorfulKK.Iterated
