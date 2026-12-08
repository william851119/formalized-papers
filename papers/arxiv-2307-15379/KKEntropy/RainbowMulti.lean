import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KKEntropy.Rainbow
open Finset Filter
open scoped Topology Classical
noncomputable section

/-- In the multigraph of §3.1 every pair has one edge of each color. -/
def multiEdges (n : ℕ) (_ : Fin 3) := (univ : Finset (Fin n)).powersetCard 2

/-- The three colors biject with the opposite vertices of a chosen three-set. -/
abbrev MultiTriangle (n : ℕ) :=
  (S : ↥((univ : Finset (Fin n)).powersetCard 3)) × (Fin 3 ≃ ↥S.val)

theorem multi_triangle_edge {n : ℕ} (t : MultiTriangle n) (i : Fin 3) :
    t.1.val.erase (t.2 i).val ∈ multiEdges n i := by
  apply mem_powersetCard_univ.mpr
  rw [card_erase_of_mem (t.2 i).property,mem_powersetCard_univ.mp t.1.property]

theorem multi_counts (n : ℕ) :
    (∀ i, (multiEdges n i).card=n.choose 2) ∧ Fintype.card (MultiTriangle n)=n.descFactorial 3 := by
  constructor
  · intro i; simp [multiEdges]
  · rw [Fintype.card_sigma]
    have one (s : ↥((univ : Finset (Fin n)).powersetCard 3)) :
        Fintype.card (Fin 3 ≃ ↥s.val)=Nat.factorial 3 := by
      have eq : Fintype.card (Fin 3)=Fintype.card ↥s.val := by
        simp [mem_powersetCard_univ.mp s.property]
      simpa using Fintype.card_equiv (Fintype.equivOfCardEq eq)
    simp only [one,sum_const,card_univ,Fintype.card_coe,card_powersetCard,Fintype.card_fin,nsmul_eq_mul]
    rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm]
    rfl

def multiRatio (n : ℕ) : ℝ := (Fintype.card (MultiTriangle n):ℝ)^2 /
  ∏ i : Fin 3, ((multiEdges n i).card:ℝ)

/-- The ratio approaches eight in the complete graph with one parallel edge of each color. -/
theorem multi_ratio_tendsto : Tendsto multiRatio atTop (𝓝 8) := by
  have shift (a : ℝ) : Tendsto (fun n : ℕ => 1-a/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat a)
  have lim := ((tendsto_const_nhds (x := (8:ℝ))).mul ((shift 2).pow 2)).div (shift 1) one_ne_zero
  apply (show Tendsto (fun n : ℕ => 8*(1-(2:ℝ)/n)^2 / (1-1/n)) atTop (𝓝 8) by
    simpa [Pi.div_def,Pi.mul_def] using lim).congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨edges,tris⟩ := multi_counts n
  have pos : (3:ℝ)≤n := by exact_mod_cast hn
  have nz : (n:ℝ)≠0 := by linarith
  have pred : (n:ℝ)-1≠0 := by linarith
  rw [multiRatio,tris]
  simp only [edges,prod_const,card_univ,Fintype.card_fin]
  rw [show n.descFactorial 3=(n-2)*n.descFactorial 2 from Nat.descFactorial_succ n 2,
    Nat.cast_mul,Nat.cast_sub (by omega : 2≤n),Nat.cast_two,Nat.cast_descFactorial_two,
    Nat.cast_choose_two]
  field_simp [nz,pred]
  ring

end
end KKEntropy.Rainbow
