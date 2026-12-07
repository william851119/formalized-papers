import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} {r : ℕ}

private def samples (S : Finset ι) (r : ℕ) := (S.powersetCard r).attach

private theorem samples_nonempty (S : Finset ι) (h : r≤S.card) : (samples S r).Nonempty := by
  obtain ⟨T,hT⟩ := powersetCard_nonempty.mpr h
  exact ⟨⟨T,hT⟩,mem_attach ..⟩

private def sampleMax {S : Finset ι} (hr : 0<r) (T : ↥(S.powersetCard r)) (f : ι→ℝ) : ℝ :=
  T.val.sup' (Finset.card_pos.mp (by simpa [(mem_powersetCard.mp T.property).2] using hr)) f

/-- The rth smallest value, counted with multiplicities in the finite domain. -/
def orderLevel (S : Finset ι) (hr : 0<r) (h : r≤S.card) (f : ι→ℝ) : ℝ :=
  (samples S r).inf' (samples_nonempty S h) (fun T => sampleMax hr T f)

theorem orderLevel_continuous {X : Type*} [TopologicalSpace X] (S : Finset ι) (hr : 0<r)
    (h : r≤S.card) (f : ι→X→ℝ) (ct : ∀i∈S,Continuous (f i)) :
    Continuous (fun x => orderLevel S hr h (fun i => f i x)) := by
  apply Continuous.finset_inf'_apply
  intro T _
  apply Continuous.finset_sup'_apply
  intro i hi
  exact ct _ ((mem_powersetCard.mp T.property).1 hi)

private theorem orderLevel_sample (S : Finset ι) (hr : 0<r) (h : r≤S.card) (f : ι→ℝ) :
    ∃ T : ↥(S.powersetCard r), orderLevel S hr h f=sampleMax hr T f := by
  obtain ⟨T,_,eq⟩ := (samples S r).exists_mem_eq_inf' (samples_nonempty S h) (fun T => sampleMax hr T f)
  exact ⟨T,eq⟩

theorem orderLevel_mem (S : Finset ι) (hr : 0<r) (h : r≤S.card) (f : ι→ℝ) :
    ∃ i∈S, f i=orderLevel S hr h f := by
  obtain ⟨T,eq⟩ := orderLevel_sample S hr h f
  obtain ⟨i,hi,e⟩ := T.val.exists_mem_eq_sup' (Finset.card_pos.mp
    (by simpa [(mem_powersetCard.mp T.property).2] using hr)) f
  exact ⟨i,(mem_powersetCard.mp T.property).1 hi,e.symm.trans eq.symm⟩

theorem orderLevel_rank (S : Finset ι) (hr : 0<r) (h : r≤S.card) (f : ι→ℝ) :
    (S.filter (fun i => f i<orderLevel S hr h f)).card<r ∧
    r≤(S.filter (fun i => f i≤orderLevel S hr h f)).card := by
  constructor
  · by_contra! neg
    obtain ⟨T,sub,sz⟩ := Finset.exists_subset_card_eq neg
    let C : ↥(S.powersetCard r) := ⟨T,mem_powersetCard.mpr ⟨sub.trans (filter_subset ..),sz⟩⟩
    have ub : orderLevel S hr h f≤sampleMax hr C f :=
      Finset.inf'_le (fun T => sampleMax hr T f) (mem_attach _ C)
    obtain ⟨i,hi,e⟩ := T.exists_mem_eq_sup' (card_pos.mp (by simpa [sz] using hr)) f
    exact (mem_filter.mp (sub hi)).2.not_ge (e ▸ ub)
  · obtain ⟨T,eq⟩ := orderLevel_sample S hr h f
    have sub : T.val⊆S.filter (fun i => f i≤orderLevel S hr h f) := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_powersetCard.mp T.property).1 hi,eq ▸ Finset.le_sup' f hi⟩
    simpa [(mem_powersetCard.mp T.property).2] using card_le_card sub

end
end ConvexHoles
