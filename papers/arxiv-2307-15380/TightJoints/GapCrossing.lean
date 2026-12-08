import TightJoints.GapEnergy
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

namespace TightJoints.GapEnergy
open Finset Set
open scoped Classical
noncomputable section
variable {S : Type*} [Fintype S]

/-- Along one scaling path, the bottom of the upper group meets the top of
the lower group before their order reverses. The cut may depend on the path. -/
theorem crossing (w : ℝ → S → ℝ) (U : Finset S) {a : ℝ} (ha : a ≤ 1)
    (upper : U.Nonempty) (lower : Uᶜ.Nonempty)
    (cont : ∀ s, ContinuousOn (fun r => w r s) (Icc a 1))
    (start : ∀ b∉U, ∀ c∈U, w 1 b ≤ w 1 c)
    (reverse : ∃ b∉U, ∃ c∈U, w a c ≤ w a b) :
    ∃ r∈Icc a 1, ∃ x : ℝ, (∀ c∈U, x≤w r c) ∧ (∀ b∉U, w r b≤x) ∧
      (∃ c∈U, w r c=x) ∧ (∃ b∉U, w r b=x) := by
  let high (r : ℝ) := U.inf' upper (w r)
  let low (r : ℝ) := Uᶜ.sup' lower (w r)
  have hh : ContinuousOn high (Icc a 1) := ContinuousOn.finset_inf'_apply upper fun c _ => cont c
  have hl : ContinuousOn low (Icc a 1) := ContinuousOn.finset_sup'_apply lower fun b _ => cont b
  have h1 : low 1 ≤ high 1 :=
    sup'_le _ _ fun b hb => le_inf' _ _ fun c hc => start b (mem_compl.mp hb) c hc
  obtain ⟨b,hb,c,hc,h⟩ := reverse
  have ha' : high a ≤ low a := ((inf'_le (w a) hc).trans h).trans (le_sup' (w a) (mem_compl.mpr hb))
  obtain ⟨r,hr,zero⟩ := intermediate_value_Icc ha (hh.sub hl)
    (show (0:ℝ) ∈ Icc (high a - low a) (high 1 - low 1) from ⟨sub_nonpos.mpr ha',sub_nonneg.mpr h1⟩)
  have eq : high r=low r := sub_eq_zero.mp zero
  obtain ⟨u,hu,eu⟩ := exists_mem_eq_inf' upper (w r)
  obtain ⟨l,hl,el⟩ := exists_mem_eq_sup' lower (w r)
  exact ⟨r,hr,high r,(fun c hc => inf'_le (w r) hc),
    (fun b hb => (le_sup' (w r) (mem_compl.mpr hb)).trans_eq eq.symm),
    ⟨u,hu,eu.symm⟩,⟨l,mem_compl.mp hl,el.symm.trans eq.symm⟩⟩

end
end TightJoints.GapEnergy
