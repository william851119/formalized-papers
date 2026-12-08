import TightJoints.EntropyMultiplicity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace TightJoints.Varieties
open Finset Real TightJoints.Multiplicity
open scoped Classical
noncomputable section
variable {L : Type*} [Fintype L]

/-- The geometric mean of edge products depends on the vertex marginals.
The identity includes unused vertices and zero interpolation counts. -/
theorem edge_geometric (G : Finset (Finset L)) (μ : G→ℝ) (prob : μ∈stdSimplex ℝ G)
    (b : L→ℝ) (nn : ∀l,0≤b l) :
    (∏ e : G,(∏l∈e.val,b l)^(μ e))=∏l,(b l)^(marginal G μ l) := by
  have row (e : G) : (∏l∈e.val,b l)^(μ e) = ∏l,(b l)^(if l∈e.val then μ e else 0) := by
    rw [←finsetProd_rpow _ _ (fun l _ => nn l)]
    have term (l : L) : (b l)^(if l∈e.val then μ e else 0) =
        if l∈e.val then (b l)^(μ e) else 1 := by split_ifs <;> simp
    simp only [term,prod_ite_mem,univ_inter]
  simp_rw [row]
  rw [prod_comm]
  exact prod_congr rfl (fun l _ => (rpow_sum_of_nonneg (nn l)
    (s := univ) (f := fun e : G => if l∈e.val then μ e else 0)
    (fun e _ => by split <;> simp [prob.1 e])).symm)

theorem exists_edge_le_mean (G : Finset (Finset L)) (μ : G→ℝ) (prob : μ∈stdSimplex ℝ G)
    (b : L→ℝ) (nn : ∀l,0≤b l) :
    ∃e : G,0<μ e ∧ (∏l∈e.val,b l)≤∏l,(b l)^(marginal G μ l) := by
  let support := univ.filter fun e : G => 0<μ e
  have positive : ∃ e,0<μ e := by
    by_contra! dead
    have total := prob.2
    simp only [fun e => (dead e).antisymm (prob.1 e),sum_const_zero,zero_ne_one] at total
  have gne : support.Nonempty := by obtain ⟨e,he⟩ := positive; exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  let F (e : G) := ∏l∈e.val,b l
  obtain ⟨e,he,least⟩ := exists_min_image support F gne
  have pos (e : G) : 0≤F e := prod_nonneg (fun l _ => nn l)
  refine ⟨e,(mem_filter.mp he).2,?_⟩
  rw [←edge_geometric G μ prob b nn]
  calc
    F e = (F e)^(∑ z,μ z) := by rw [prob.2,rpow_one]
    _ = ∏z,(F e)^(μ z) := rpow_sum_of_nonneg (pos _) (fun z _ => prob.1 z)
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => rpow_nonneg (pos _) _)
      intro z _
      rcases (prob.1 z).eq_or_lt with zero|positive
      · simp [←zero]
      · exact rpow_le_rpow (pos _) (least z (mem_filter.mpr ⟨mem_univ _,positive⟩)) positive.le

omit [Fintype L] in
theorem marginal_pos (G : Finset (Finset L)) (μ : G→ℝ) (prob : μ∈stdSimplex ℝ G)
    (e : G) (pos : 0<μ e) (l : L) (hl : l∈e.val) : 0<marginal G μ l := by
  apply pos.trans_le
  unfold marginal
  simpa only [if_pos hl] using (single_le_sum (s:=univ) (f:=fun u : G => if l∈u.val then μ u else 0)
    (fun u _ => by split <;> simp [prob.1 u]) (mem_univ e))

end
end TightJoints.Varieties
