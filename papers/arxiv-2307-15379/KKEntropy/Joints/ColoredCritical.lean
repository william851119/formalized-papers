import KKEntropy.Joints.Critical
import KKEntropy.Joints.Balancing

namespace KKEntropy.Joints.Configuration
open Finset Real
open scoped Classical
noncomputable section
variable {F P L : Type*} [Field F] [Fintype P] [Fintype L] {d : ℕ} (C : Configuration F P L d)

def CriticalCost (w : L → ℝ) : Prop := ∀ T : Finset P,T.Nonempty → T≠univ →
    (∑ l,w l)/(Fintype.card P)*T.card < ∑ l∈C.linesOn T,w l

/-- Minimize weighted line cost per marked joint and take a smallest minimizer. -/
theorem exists_criticalCost [Nonempty P] (w : L→ℝ) (nn : ∀ l,0≤w l) :
    ∃ S : Finset P,S.Nonempty ∧ (C.induced S).CriticalCost (fun l => w l.val) ∧
      (∑ l∈C.linesOn S,w l)/(S.card:ℝ) ≤ (∑ l,w l)/(Fintype.card P) := by
  classical
  let sets : Finset (Finset P) := univ.filter Finset.Nonempty
  let cost (S : Finset P) := (∑ l∈C.linesOn S,w l)/(S.card:ℝ)
  have mem : (univ : Finset P)∈sets := mem_filter.mpr ⟨mem_univ _,univ_nonempty⟩
  obtain ⟨T,hT,least⟩ := exists_min_image sets cost ⟨univ,mem⟩
  let best := sets.filter (fun S => cost S=cost T)
  obtain ⟨S,hs,minsize⟩ := exists_min_image best Finset.card ⟨T,mem_filter.mpr ⟨hT,rfl⟩⟩
  obtain ⟨hs',eq⟩ := mem_filter.mp hs
  have ne := (mem_filter.mp hs').2
  refine ⟨S,ne,?_,?_⟩
  · intro U neU proper
    let R := U.image Subtype.val
    have size : R.card=U.card := card_image_of_injective _ Subtype.val_injective
    have pos : 0<(R.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (neU.image _))
    have small : R.card<S.card := by
      rw [size,←Fintype.card_coe S,←card_univ]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,proper⟩)
    have hR : R∈sets := mem_filter.mpr ⟨mem_univ _,neU.image _⟩
    have better : cost S<cost R := by
      rw [eq]
      refine lt_of_le_of_ne (least R hR) (fun same => (not_le_of_gt small) ?_)
      exact minsize R (mem_filter.mpr ⟨hR,same.symm⟩)
    have transfer : (∑ l∈(C.induced S).linesOn U,w l.val)=∑ l∈C.linesOn R,w l := by
      rw [←C.linesOn_image S U,sum_image (fun _ _ _ _ eq => Subtype.ext eq)]
    rw [transfer,Fintype.card_coe,sum_coe_sort,← size]
    exact (lt_div_iff₀ pos).mp better
  · have first := least univ mem
    change cost S≤_
    rw [eq]
    apply first.trans
    dsimp [cost]
    exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => nn l)) (Nat.cast_nonneg _)

end
end KKEntropy.Joints.Configuration
