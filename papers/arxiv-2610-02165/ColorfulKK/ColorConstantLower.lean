import ColorfulKK.TriangleBlowup
import Mathlib.Analysis.SpecificLimits.Basic

namespace ColorfulKK.ColorSizes
open Finset Filter Real
open scoped Classical Topology
noncomputable section

private theorem sides {α : Fin 3→ℝ} (h : validShares α) :
    ∃a b c : ℝ,0<a ∧ 0<b ∧ 0<c ∧ a*b=α 0 ∧ a*c=α 1 ∧ b*c=α 2 ∧ a*b*c=sqrt (∏i,α i) := by
  let s := sqrt (∏i,α i)
  have sp : 0<s := sqrt_pos.mpr (prod_pos fun i _=>h.1 i)
  have sq : s^2=α 0*α 1*α 2 := by dsimp [s]; rw [sq_sqrt (prod_nonneg fun i _=>(h.1 i).le),Fin.prod_univ_three]
  refine ⟨s/α 2,s/α 1,s/α 0,div_pos sp (h.1 2),div_pos sp (h.1 1),div_pos sp (h.1 0),?_,?_,?_,?_⟩
  · field_simp [(h.1 2).ne',(h.1 1).ne']; nlinarith only [sq]
  · field_simp [(h.1 2).ne',(h.1 0).ne']; nlinarith only [sq]
  · field_simp [(h.1 1).ne',(h.1 0).ne']; nlinarith only [sq]
  · change _=s
    field_simp [(h.1 0).ne',(h.1 1).ne',(h.1 2).ne']
    linear_combination sq

private theorem norm_square (α : Fin 3→ℝ) (k : ℕ) :
    normalization α (k^2)=sqrt (∏i,α i)*(k:ℝ)^3 := by
  rw [normalization,Nat.cast_pow,←rpow_natCast_mul (Nat.cast_nonneg k)]
  norm_num

theorem one_le_admissible {α : Fin 3→ℝ} (h : validShares α) {C : ℝ} (adm : AdmissibleColorConstant α C) : 1≤C := by
  obtain ⟨a,b,c,ap,bp,cp,ab,ac,bc,abc⟩ := sides h
  let f (x : ℝ) (k : ℕ) := ⌊x*k⌋₊
  have low (x : ℝ) (xp : 0<x) (k : ℕ) : (f x k:ℝ)≤x*k := Nat.floor_le (mul_nonneg xp.le (Nat.cast_nonneg k))
  have cap (x y : ℝ) (xp : 0<x) (yp : 0<y) (k : ℕ) :
      ((f x k*f y k:ℕ):ℝ)≤x*y*(k^2:ℕ) := by
    push_cast
    calc
      _ ≤ (x*k)*(y*k) := mul_le_mul (low x xp k) (low y yp k) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have fits (k : ℕ) (i : Fin 3) :
      (((tripartite (f a k) (f b k) (f c k)).colorEdges i).card:ℝ)≤α i*(k^2:ℕ) := by
    rw [tripartite_edges]
    fin_cases i
    · exact ab ▸ cap a b ap bp k
    · exact ac ▸ cap a c ap cp k
    · exact bc ▸ cap b c bp cp k
  have lim (x : ℝ) (xp : 0<x) : Tendsto (fun k : ℕ=>(f x k:ℝ)/k) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop xp.le).comp tendsto_natCast_atTop_atTop
  have limit := ((lim a ap).mul (lim b bp)).mul (lim c cp)
  by_contra! bad
  let ε := (1-C)/2
  have ep : 0<ε := by dsimp [ε]; linarith
  have bound := (tendsto_pow_atTop (n:=2) (by decide : 2≠0)).eventually (adm ε ep)
  have est : ∀ᶠ k : ℕ in atTop,
      (f a k:ℝ)/k*((f b k:ℝ)/k)*((f c k:ℝ)/k)≤(C+ε)*sqrt (∏i,α i) := by
    filter_upwards [bound,eventually_ge_atTop 1] with k hk kp
    have upper := hk _ (tripartite (f a k) (f b k) (f c k)) (fits k)
    have lower := tripartite_triangles (f a k) (f b k) (f c k)
    rw [norm_square] at upper
    have base := (show (f a k:ℝ)*(f b k:ℝ)*(f c k:ℝ)≤((tripartite (f a k) (f b k) (f c k)).cliques 3).card by exact_mod_cast lower).trans upper
    have p : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    field_simp
    nlinarith only [base]
  have final := le_of_tendsto limit est
  change a*b*c≤(C+ε)*sqrt (∏i,α i) at final
  rw [←abc] at final
  have pos := mul_pos (mul_pos ap bp) cp
  dsimp only [ε] at final
  nlinarith [mul_pos (sub_pos.mpr bad) pos]

theorem question7_1_bounds {α : Fin 3→ℝ} (h : validShares α) :
    1≤bestColorConstant α ∧ bestColorConstant α≤sqrt 2 := by
  have top := sqrt_two_admissible h
  exact ⟨le_csInf ⟨_,top⟩ (fun _ hc=>one_le_admissible h hc),csInf_le ⟨1,fun _ hc=>one_le_admissible h hc⟩ top⟩

end
end ColorfulKK.ColorSizes
