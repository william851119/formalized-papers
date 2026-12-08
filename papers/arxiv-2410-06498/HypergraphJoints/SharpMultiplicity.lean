import HypergraphJoints.LayerEntropy
import HypergraphJoints.IndependentCopies

namespace HypergraphJoints.Sharp
open Finset Real CliquePowers.Entropy TightJoints.SetTheory.Projected
open scoped Classical
noncomputable section
variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K] {d r : ℕ} {e : V ↪ K}
    (H : Pattern d r) (N : Nodes e d) (hd : 0 < d) {w : H.Edge → ℝ} (hw : H.Covers w)

private def randomWitness (D : Layer V d) (u : Fin d ≃ ↥D.val) : (arrangement H N hd).Witness D :=
  ⟨labels H D u, forms H N hd D u⟩

private theorem color_size (i : Fin r) (a : H.Class i) : a.val.card = d-H.dim i := by
  have := H.uniform i a.val a.property
  omega

private theorem random_entropy (D : Layer V d) [Nonempty (Fin d ≃ ↥D.val)] (i : Fin r) :
    let ν := push (randomBijection (X := Fin d) (Y := ↥D.val)) (randomWitness H N hd D)
    nats (push (H.sample hw ν i) (H.observation (fun t : (arrangement H N hd).Witness D => t.val) i)) =
      log (d.choose (d-H.dim i) : ℝ) := by
  dsimp only
  rw [Pattern.sample,independent_push_first,push_comp]
  have h := random_layer_entropy (X := Fin d) (Y := ↥D.val) (H.edgeLaw hw i)
    (fun a : H.Class i => a.val) (color_size H i)
  rw [Fintype.card_coe,layer_size D] at h
  apply Eq.trans _ h
  apply nats_fibers
  intro a b
  simp only [Function.comp_apply,Pattern.observation,randomWitness,labels, mappedSubset,
    Subtype.mk.injEq,localEmbedding,←Finset.map_map,Finset.map_inj]

private theorem local_upper (D : Layer V d) (ν : Law ((arrangement H N hd).Witness D)) (i : Fin r) :
    nats (push (H.sample hw ν i) (H.observation (fun t : (arrangement H N hd).Witness D => t.val) i)) ≤
      log (d.choose (d-H.dim i) : ℝ) := by
  let C := arrangement H N hd
  let μ := push (H.sample hw ν i) (H.observation (fun t : C.Witness D => t.val) i)
  have sub : (support μ).image Subtype.val ⊆ D.val.powersetCard (d-H.dim i) := by
    intro F hF
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hF
    obtain ⟨⟨T,a⟩,rfl,_⟩ := (push_mass_pos_iff ..).mp ((mem_support μ l).mp hl)
    have inc := T.property.contains H _ ⟨i,a⟩
    have lc := layer_size (T.val ⟨i,a⟩)
    have le : (T.val ⟨i,a⟩).val.card ≤ d := lc.trans_le (Nat.sub_le d (H.dim i))
    exact mem_powersetCard.mpr ⟨(point_incident_iff N hd D _ le).mp inc,lc⟩
  have cap := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective, card_powersetCard, layer_size D] at cap
  exact (support_bound μ).1.trans (log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty μ)))
    (Nat.cast_le.mpr cap))

/-- Exact multiplicity in the complete hyperplane arrangement: choosing a uniform
ordering makes every incident flat in every color equally likely. -/
theorem logMultiplicity (D : Layer V d) :
    log ((arrangement H N hd).multiplicity hw D) = ∑ i, H.subtotal w i *
      (log (d.choose (d-H.dim i) : ℝ) - nats (H.edgeLaw hw i)) := by
  haveI : Nonempty (Fin d ≃ ↥D.val) := ⟨Fintype.equivOfCardEq (by simp [layer_size D])⟩
  let C := arrangement H N hd
  apply le_antisymm
  · rw [C.log_multiplicity hw D,C.logValue_eq]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (local_upper H N hd hw D _ i) _) (H.subtotal_nonneg hw i)
  · let ν := push (randomBijection (X := Fin d) (Y := ↥D.val)) (randomWitness H N hd D)
    have h := C.le_log_multiplicity hw D ν
    rw [C.logValue_eq] at h
    convert! h using 1
    apply sum_congr rfl
    intro i _
    rw [random_entropy H N hd hw D i]

end
end HypergraphJoints.Sharp
