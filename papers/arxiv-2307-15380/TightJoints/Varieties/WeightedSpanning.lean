import TightJoints.Varieties.EdgeMean
import TightJoints.Varieties.NormalCounts
import TightJoints.Varieties.Ambient

namespace TightJoints.Varieties.Incidences
open Curves Module Finset Filter Real TightJoints.Multiplicity
open scoped Classical Topology
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
variable {V : L→Variety K d} (C : Incidences V P)

/-- The normalized polynomial dimension estimate holds for every
handicap and the geometric mean for every edge distribution. -/
theorem weighted_spanning [Nonempty P] (tag : P→ℕ) (a : P→ℤ) (n : ℕ)
    (G : P→Finset (Finset L)) (μ : ∀p,G p→ℝ) (prob : ∀p,μ p∈stdSimplex ℝ (G p))
    (joint : ∀p,∀e : G p,IsJoint V (C.point p) e.val)
    (marked : ∀p l,0<marginal (G p) (μ p) l → p∈C.sites l)
    (M : ℕ) (constant : ∀p,∀e : G p,0<μ p e → (∏l∈e.val,(V l).dim.factorial)=M) :
    (M:ℝ)/((n:ℝ)+1)^d*((n+1+d).choose d) ≤
      ∑p,∏l,(C.normCount tag n a p l)^(marginal (G p) (μ p) l) := by
  choose e positive small using fun p => exists_edge_le_mean (G p) (μ p) (prob p)
    (C.normCount tag n a p) (C.norm_nonneg tag n a p)
  have inc (p) (l) (hl : l∈(e p).val) : p∈C.sites l :=
    marked p l (marginal_pos (G p) (μ p) (prob p) (e p) (positive p) l hl)
  have span := C.spanning tag a (n+1) (fun p => (e p).val) (fun p => joint p (e p)) inc
  let k : ℝ := (M:ℝ)/((n:ℝ)+1)^d
  have nn : 0≤k := by dsimp [k]; positivity
  have norm (p) : ∏l∈(e p).val,C.normCount tag n a p l =
      k*(∏l∈(e p).val,C.count tag a (n+1) p l:ℕ) := by
    simp only [normCount,prod_mul_distrib,Nat.cast_prod]
    congr 1
    simp only [Variety.factor,prod_div_distrib,←Nat.cast_prod,prod_pow_eq_pow_sum]
    rw [constant p (e p) (positive p),joint_dimensions _ _ _ (joint p (e p))]
  have spanR : (((n+1+d).choose d):ℝ) ≤ ∑p,((∏l∈(e p).val,C.count tag a (n+1) p l:ℕ):ℝ) := by exact_mod_cast span
  refine (mul_le_mul_of_nonneg_left spanR nn).trans ?_
  rw [mul_sum]
  exact sum_le_sum (fun p _ => (norm p).symm.le.trans (small p))

end
end TightJoints.Varieties.Incidences
