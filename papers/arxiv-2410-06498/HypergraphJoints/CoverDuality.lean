import HypergraphJoints.ConeCover
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.BigOperators.Field

namespace HypergraphJoints.Cone
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ} (H : Finset (Finset (Fin d)))

private def load (w : H → ℝ) (j : Fin d) := ∑ e : H, if j ∈ e.val then w e else 0

private def payoff (x : Fin d → ℝ) (w : H → ℝ) := ∑ e : H, (∑ j ∈ e.val, x j) * w e

private theorem payoff_swap (x : Fin d → ℝ) (w : H → ℝ) :
    payoff H x w = ∑ j, x j * load H w j := by
  simp only [payoff,load,sum_mul,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [←sum_filter]
  simp

private def linearSum {ι : Type*} [Fintype ι] (c : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ i, u i * c i
  map_add' u v := by simp [add_mul,sum_add_distrib]
  map_smul' a u := by simp [mul_assoc,mul_sum]

private theorem saddle [Nonempty (Fin d)] [Nonempty H] :
    ∃ x ∈ stdSimplex ℝ (Fin d), ∃ w ∈ stdSimplex ℝ H,
      IsSaddlePointOn (stdSimplex ℝ (Fin d)) (stdSimplex ℝ H) (payoff H) x w := by
  have left (w : H → ℝ) : (fun x => payoff H x w) = linearSum (load H w) :=
    funext fun x => payoff_swap H x w
  have right (x : Fin d → ℝ) : payoff H x = linearSum (fun e : H => ∑ j ∈ e.val, x j) := by
    funext w
    simp only [payoff,linearSum,LinearMap.coe_mk,AddHom.coe_mk]
    exact sum_congr rfl (fun _ _ => mul_comm ..)
  apply Sion.exists_isSaddlePointOn
  · exact ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary (Fin d))⟩
  · exact convex_stdSimplex ..
  · exact isCompact_stdSimplex ..
  · intro w _
    rw [left]
    exact (LinearMap.continuous_on_pi _).continuousOn.lowerSemicontinuousOn
  · intro w _
    rw [left]
    exact ((linearSum _).convexOn (convex_stdSimplex ..)).quasiconvexOn
  · exact convex_stdSimplex ..
  · exact ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary H)⟩
  · exact isCompact_stdSimplex ..
  · intro x _
    rw [right]
    exact (LinearMap.continuous_on_pi _).continuousOn.upperSemicontinuousOn
  · intro x _
    rw [right]
    exact ((linearSum _).concaveOn (convex_stdSimplex ..)).quasiconcaveOn

theorem weak_duality {x : Fin d → ℝ} {w : H → ℝ} (hx : Dual H x) (hw : Cover H w) :
    ∑ j, x j ≤ ∑ e, w e := by
  calc
    ∑ j, x j ≤ ∑ j, x j * load H w j := sum_le_sum fun j _ =>
      le_mul_of_one_le_right (hx.nonneg j) (hw.cover j)
    _ = payoff H x w := (payoff_swap H x w).symm
    _ ≤ ∑ e, w e := sum_le_sum fun e _ => mul_le_of_le_one_left (hw.nonneg e) (hx.edge e.val e.property)

private theorem attained {x : Fin d → ℝ} {w : H → ℝ} (hx : Dual H x) (hw : Cover H w)
    (eq : ∑ j, x j = ∑ e, w e) : ∑ e, w e = rho H := by
  unfold rho
  apply le_antisymm
  · refine le_csInf ⟨_, w, hw, rfl⟩ ?_
    rintro _ ⟨v,hv,rfl⟩
    exact eq ▸ weak_duality H hx hv
  · refine csInf_le ?_ ⟨w, hw, rfl⟩
    exact ⟨0, fun _ ⟨v,hv,eqv⟩ => eqv ▸ sum_nonneg fun e _ => hv.nonneg e⟩

/-- The minimum fractional edge cover and the dual vertex packing have equal,
attained values. Pure strategies in the incidence game give the individual
cover and packing constraints. -/
theorem optimal_weights (h : NoIsolates H) :
    (∃ w, Cover H w ∧ ∑ e, w e = rho H) ∧ ∃ x, Dual H x ∧ ∑ j, x j = rho H := by
  cases isEmpty_or_nonempty (Fin d) with
  | inl empty =>
    let x : Fin d → ℝ := 0
    let w : H → ℝ := 0
    have hx : Dual H x := ⟨fun _ => le_rfl, fun e _ => by simp [x]⟩
    have hw : Cover H w := ⟨fun _ => le_rfl, fun j => isEmptyElim j⟩
    have eq : ∑ j, x j = ∑ e, w e := by simp [x,w]
    exact ⟨⟨w,hw,attained H hx hw eq⟩,⟨x,hx,eq.trans (attained H hx hw eq)⟩⟩
  | inr ne =>
    obtain ⟨e,he,_⟩ := h (Classical.arbitrary (Fin d))
    haveI : Nonempty H := ⟨⟨e,he⟩⟩
    obtain ⟨u,hu,v,hv,hs⟩ := saddle H
    let c := payoff H u v
    have edge (e : H) : ∑ j ∈ e.val, u j ≤ c := by
      have := hs u hu (Pi.single e 1) (single_mem_stdSimplex ℝ e)
      simpa [c,payoff,Pi.single_apply,mul_ite] using this
    have vertex (j : Fin d) : c ≤ load H v j := by
      have := hs (Pi.single j 1) (single_mem_stdSimplex ℝ j) v hv
      simpa only [payoff_swap H (Pi.single j 1), Pi.single_apply,ite_mul,one_mul,zero_mul,
        sum_ite_eq',mem_univ,if_true] using this
    have positive : ∃ j, 0 < u j := by
      by_contra! all
      have := sum_nonpos (s := univ) (fun j _ => all j)
      linarith [hu.2]
    obtain ⟨j,hj⟩ := positive
    obtain ⟨f,hf,hjf⟩ := h j
    have cp : 0 < c := hj.trans_le ((single_le_sum (fun k _ => hu.1 k) hjf).trans (edge ⟨f,hf⟩))
    let x := fun j => u j / c
    let w := fun e => v e / c
    have hx : Dual H x := ⟨fun j => div_nonneg (hu.1 _) cp.le, fun e he => by
      simpa only [x,←sum_div,div_le_one cp] using edge ⟨e,he⟩⟩
    have hw : Cover H w := ⟨fun e => div_nonneg (hv.1 _) cp.le, fun j => by
      have id : (∑ e : H, if j ∈ e.val then w e else 0) = load H v j / c := by
        simp only [load,sum_div,w,ite_div,zero_div]
      rw [id,one_le_div cp]
      exact vertex j⟩
    have eq : ∑ j, x j = ∑ e, w e := by simp only [x,w,←sum_div,hu.2,hv.2]
    exact ⟨⟨w,hw,attained H hx hw eq⟩,⟨x,hx,eq.trans (attained H hx hw eq)⟩⟩

end
end HypergraphJoints.Cone
