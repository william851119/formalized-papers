import GraphPolyNormal.SplitCoefficients
import GraphPolyNormal.LatticeVariance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace GraphPolyNormal.Split
open Filter Finset
open scoped Topology Classical
noncomputable section

def independentExtra (k : ℝ) (n : ℕ) := ⌊k*n⌋₊
def cliqueExtra (k : ℝ) (n : ℕ) := n-independentExtra k n

theorem part_sizes {k : ℝ} (lo : 0≤k) (hi : k≤1) (n : ℕ) :
    independentExtra k n+cliqueExtra k n=n := by
  have le : independentExtra k n≤n := by
    have z := (Nat.floor_le (mul_nonneg lo (n.cast_nonneg (α:=ℝ)))).trans
      (mul_le_of_le_one_left (n.cast_nonneg (α:=ℝ)) hi)
    exact_mod_cast z
  dsimp [cliqueExtra]
  omega

private theorem proportions {k : ℝ} (lo : 0≤k) (hi : k≤1) :
    Tendsto (fun n=>(independentExtra k n:ℝ)/n) atTop (𝓝 k) ∧
    Tendsto (fun n=>(cliqueExtra k n:ℝ)/n) atTop (𝓝 (1-k)) := by
  have A : Tendsto (fun n=>(independentExtra k n:ℝ)/n) atTop (𝓝 k) :=
    (tendsto_nat_floor_mul_div_atTop lo).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨A,(tendsto_const_nhds.sub A).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have eq : (independentExtra k n:ℝ)+cliqueExtra k n=n := by exact_mod_cast part_sizes lo hi n
  have nz : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp
  linarith

theorem split_limits {k : ℝ} (lo : 0≤k) (hi : k<1) :
    Tendsto (fun n=>
      ((graph (independentExtra k n) (cliqueExtra k n)).edgeFinset.card:ℝ)/
      (Fintype.card (Vertex (independentExtra k n) (cliqueExtra k n)):ℝ)^2)
      atTop (𝓝 ((1-k^2)/2)) ∧
    Tendsto (fun n=>variance (row (independentExtra k n) (cliqueExtra k n)))
      atTop (𝓝 ((k^2-k+1)/(1-k))) := by
  let A n := (independentExtra k n:ℝ)/n
  let B n := (cliqueExtra k n:ℝ)/n
  let I (n:ℕ) := 1/(n:ℝ)
  have a : Tendsto A atTop (𝓝 k) := (proportions lo hi.le).1
  have b : Tendsto B atTop (𝓝 (1-k)) := (proportions lo hi.le).2
  have i : Tendsto I atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have nz : 1-k≠0 := by linarith
  constructor
  · have h := (((a.add i).mul (b.add i)).add ((b.add i).mul ((a.add b).add i))).div
      ((tendsto_const_nhds (x:=(2:ℝ))).mul (((a.add b).add (i.const_mul 2)).pow 2))
      (by norm_num)
    convert! h.congr' ?_ using 2
    · ring
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have z : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
      have eq : 2*((graph (independentExtra k n) (cliqueExtra k n)).edgeFinset.card:ℝ)=
          ((independentExtra k n:ℝ)+1)*((cliqueExtra k n:ℝ)+1)+
          ((cliqueExtra k n:ℝ)+1)*((independentExtra k n:ℝ)+cliqueExtra k n+1) := by
        exact_mod_cast edge_count (independentExtra k n) (cliqueExtra k n)
      dsimp [A,B,I]
      rw [vertex_card]
      push_cast
      field_simp
      linear_combination -eq
  · have h := (((a.mul (b.add i)).div ((b.add (i.const_mul 2)).pow 2) (by simpa using nz)).add
      (((b.add i).mul ((a.add b).add (i.const_mul 2))).div (((a.add b).add (i.const_mul 3)).pow 2)
        (by norm_num)))
    convert! h.congr' ?_ using 2
    · simp only [mul_zero,add_zero,show k+(1-k)=1 by ring,one_pow,div_one,mul_one]
      field_simp [nz]
      ring
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have z : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
      dsimp [A,B,I]
      rw [variance_exact]
      field_simp

/-- The connected examples realizing each positive limiting edge density
in Remarks 4.1 and 4.2(ii). -/
theorem remark4_2_ii {r : ℝ} (pos : 0<r) (half : r≤1/2) :
    ∃ a b : ℕ→ℕ,
      (∀n,(graph (a n) (b n)).Connected) ∧
      Tendsto (fun n=>Fintype.card (Vertex (a n) (b n))) atTop atTop ∧
      Tendsto (fun n=>((graph (a n) (b n)).edgeFinset.card:ℝ)/(Fintype.card (Vertex (a n) (b n)):ℝ)^2)
        atTop (𝓝 r) ∧ ¬Normal (fun n=>row (a n) (b n)) := by
  let k := Real.sqrt (1-2*r)
  have lo : 0≤k := Real.sqrt_nonneg _
  have kv : k^2=1-2*r := Real.sq_sqrt (by linarith)
  have hi : k<1 := by nlinarith
  have h := split_limits lo hi
  refine ⟨independentExtra k,cliqueExtra k,fun _=>connected _ _,?_,?_,?_⟩
  · simp only [vertex_card,part_sizes lo hi.le]
    exact tendsto_add_atTop_nat 2
  · convert! h.1 using 2
    linarith
  · exact fun normal=>not_tendsto_atTop_of_tendsto_nhds h.2 (variance_diverges normal)

end
end GraphPolyNormal.Split
