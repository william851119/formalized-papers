import ConvexHoles.HoleCount
import Mathlib.Analysis.Normed.Operator.Banach

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

private theorem two_on_line {V : Finset (Space 2)} (gp : GeneralPosition V)
    {W : AffineSubspace ℝ (Space 2)} (small : Module.finrank ℝ W.direction<2)
    {p q : Space 2} (hp : p∈V) (hq : q∈V) (pq : p≠q) (pw : p∈W) (qw : q∈W)
    {x : Space 2} (xv : x∈V) (xw : x∈W) : x=p ∨ x=q := by
  by_contra! neg
  have sub : ({x,p,q}:Finset _)⊆V.filter (·∈W) := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> exact mem_filter.mpr ⟨by assumption,by assumption⟩
  have h := (card_le_card sub).trans (gp W small)
  simp [neg.1,neg.2,pq] at h
  omega

/-- A planar height vanishing on p,q, equal to one at a, and nonzero at every
other point of a finite configuration in general position. -/
theorem planar_height {V : Finset (Space 2)} (gp : GeneralPosition V) {p q a : Space 2}
    (hp : p∈V) (hq : q∈V) (ha : a∈V) (pq : p≠q) (ap : a≠p) (aq : a≠q) :
    ∃ f : Space 2 →ᵃ[ℝ] ℝ, f p=0 ∧ f q=0 ∧ f a=1 ∧
      ∀ x∈V, f x=0 → x=p ∨ x=q := by
  let L := ℝ ∙ (q-p)
  let W := AffineSubspace.mk' p L
  have dim : Module.finrank ℝ W.direction < 2 := by
    rw [show W.direction=L from AffineSubspace.direction_mk' ..,show Module.finrank ℝ L=1 from
      finrank_span_singleton (sub_ne_zero.mpr pq.symm)]
    decide
  have qp : q-p∈L := Submodule.mem_span_singleton_self _
  have diff : a-p∉L := by
    intro ax
    exact (two_on_line gp dim hp hq pq (AffineSubspace.self_mem_mk' ..)
      (AffineSubspace.mem_mk'.mpr qp) ha (AffineSubspace.mem_mk'.mpr ax)).elim ap aq
  obtain ⟨g,nz,van⟩ := Submodule.exists_le_ker_of_notMem diff
  let f : Space 2 →ᵃ[ℝ] ℝ := (g (a-p))⁻¹ •
    (g.toAffineMap - AffineMap.const ℝ (Space 2) (g p))
  have ev (x : Space 2) : f x=(g (a-p))⁻¹ * g (x-p) := by simp [f,map_sub]
  refine ⟨f,by rw [ev]; simp,by rw [ev,van qp]; simp,by rw [ev,inv_mul_cancel₀ nz],?_⟩
  intro x xv zero
  have gq : q-p∈g.ker := van qp
  have gx : x-p∈g.ker := by
    rw [ev,mul_eq_zero] at zero
    exact zero.resolve_left (inv_ne_zero nz)
  have dk : g.ker<⊤ := lt_top_iff_ne_top.mpr fun top => nz (show a-p∈g.ker by rw [top]; trivial)
  have rank : Module.finrank ℝ (AffineSubspace.mk' p g.ker).direction<2 := by
    rw [AffineSubspace.direction_mk']
    simpa using Submodule.finrank_lt_finrank_of_lt dk
  exact two_on_line gp rank hp hq pq (AffineSubspace.self_mem_mk' ..)
    (AffineSubspace.mem_mk'.mpr gq) xv (AffineSubspace.mem_mk'.mpr gx)

theorem affine_mix (f : Space 2 →ᵃ[ℝ] ℝ) {a b : ℝ} (sum : a+b=1) (p q : Space 2) :
    f (a • p+b • q) = a*f p+b*f q := by
  have eq := f.apply_lineMap p q b
  simpa [AffineMap.lineMap_apply_module,show 1-b=a by linarith,smul_eq_mul] using eq

theorem height_open {f : Space 2 →ᵃ[ℝ] ℝ} {p a : Space 2} (hp : f p=0) (ha : f a=1) : IsOpenMap f := by
  apply f.isOpenMap f.continuous_of_finiteDimensional
  intro t
  exact ⟨AffineMap.lineMap p a t, by rw [f.apply_lineMap,hp,ha,AffineMap.lineMap_apply_ring]; ring⟩

end
end ConvexHoles
