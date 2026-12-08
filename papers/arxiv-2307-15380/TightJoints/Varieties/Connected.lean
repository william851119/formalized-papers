import TightJoints.Varieties.Allocation

namespace TightJoints.Varieties
open Curves Module Finset TightJoints.Multiplicity
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Nonempty P] [Fintype L] {d : ℕ}

/-- Normalized interpolation allocation for a connected support in
Theorems 6.3 and 6.6. The local conditions and their capacities come
from the coordinate rings of the supplied smooth, transverse varieties. -/
theorem connected_degree_allocation (V : L→Variety K d) (x : P→Point d K)
    (inj : Function.Injective x) (G : P→Finset (Finset L)) (μ : ∀p,G p→ℝ)
    (prob : ∀p,μ p∈stdSimplex ℝ (G p)) (joint : ∀p,∀e : G p,IsJoint V (x p) e.val)
    (ω : P→ℝ) (ωp : ∀p,0<ω p) (conn : ConnectedSupport (fun p => marginal (G p) (μ p)))
    (M : ℕ) (constant : ∀p,∀e : G p,0<μ p e → (∏l∈e.val,(V l).dim.factorial)=M) :
    ∃ (b : P→L→ℝ) (W : ℝ), 0<W ∧ (∀p l,0≤b p l) ∧
      (∀p l,marginal (G p) (μ p) l=0 → b p l=0) ∧ (∀l,(∑p,b p l)≤(V l).degree) ∧
      (∀p,ω p*W=∏l,(b p l)^(marginal (G p) (μ p) l)) ∧
      (M:ℝ)/d.factorial≤(∑p,ω p)*W := by
  classical
  let w (p : P) := marginal (G p) (μ p)
  let sites (l : L) := univ.filter (fun p => 0<w p l)
  have on (p l) (pos : 0<w p l) : (V l).On (x p) := by
    have hit : ∃e : G p,l∈e.val := by
      by_contra! absent
      simp [w,marginal,absent] at pos
    obtain ⟨e,he⟩ := hit
    obtain ⟨_,regular⟩ := joint p e
    exact (regular ⟨l,he⟩).choose
  let C : Incidences V P := ⟨x,inj,sites,fun l p hp => on p l (mem_filter.mp hp).2⟩
  let tag (p : P) := ((Fintype.equivFin P) p).val
  have unique : Function.Injective tag := Fin.val_injective.comp (Fintype.equivFin P).injective
  have marked (p l) : p∈C.sites l ↔ 0<w p l := by simp [C,sites]
  let p := Classical.arbitrary P
  obtain ⟨e,ep,_⟩ := exists_edge_le_mean (G p) (μ p) (prob p) (fun _ => 1) (by simp)
  have positive : 0<M := (constant p e ep) ▸ prod_pos (fun _ _ => Nat.factorial_pos _)
  exact C.allocation tag unique G μ prob joint ω ωp w (fun _ => rfl) marked conn M positive constant

end
end TightJoints.Varieties
