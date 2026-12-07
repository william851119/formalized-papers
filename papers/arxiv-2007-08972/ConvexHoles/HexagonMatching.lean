import ConvexHoles.HexagonCoverage
import ConvexHoles.HexagonSectorCount

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical Fin.NatCast
noncomputable section

/-- A nonempty deeper layer forces three or more vertices on its
enclosing layer, directly from planar general position. -/
theorem layer_card_of_core {U V : Finset Pt} (gp : GeneralPosition V) (uv : U⊆V)
    (deep : (core U).Nonempty) : 3≤(layer U).card := by
  obtain ⟨d,dc⟩ := deep
  obtain ⟨du,db⟩ := mem_sdiff.mp dc
  by_contra! small
  let G := insert d (layer U)
  have inside : G⊆V := insert_subset (uv du) ((filter_subset ..).trans uv)
  have size : G.card≤2+1 := by dsimp [G]; rw [card_insert_of_notMem db]; omega
  have cv := Valtr.small_convex_position gp inside size
  have vert := cv d (mem_insert_self ..)
  have out := (extreme_iff_not_in_erase (mem_insert_self d (layer U))).mp vert
  rw [erase_insert db,layer_hull] at out
  exact out (subset_convexHull ℝ _ du)

/-- The chosen apex read as a point, when occupied. -/
def apexAt {n : ℕ} [NeZero n] (V U : Finset Pt) (B : Fin n → Pt) (d : Pt) (i : Fin n) :=
  (fanApex V U B d i).getD d

theorem apexAt_some {n : ℕ} [NeZero n] {V U : Finset Pt} {B : Fin n → Pt} {d : Pt} {i : Fin n}
    (occupied : (fanApex V U B d i).isSome=true) : fanApex V U B d i=some (apexAt V U B d i) := by
  cases eq : fanApex V U B d i with
  | none => simp [eq] at occupied
  | some w => simp [apexAt,eq]

/-- The geometric input of the Valtr multiple-sector lemma for a fixed
center. Only runs of occupied sectors with length less than b occur. -/
def RunBound {b : ℕ} [NeZero b] (V A U : Finset Pt) (B : Fin b → Pt) (d : Pt) :=
  ∀i t,t<b → (∀k<t,(fanApex V U B d (i+(k:Fin b))).isSome=true) →
    (sectorRun (outerSector V A U B d) i t).card≤t+1

namespace LayeredFan
variable {b c : ℕ} [NeZero b] [NeZero c] {V A U : Finset Pt} {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt}
variable (h : LayeredFan V U B C d)
include h

theorem all_occupied (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H)
    (av : A⊆V) (dis : Disjoint A U) (more : b<A.card) (runs : RunBound V A U B d) :
    ∀i,(fanApex V U B d i).isSome=true := by
  by_contra! gap
  obtain ⟨i,absent⟩ := gap
  have bound := sector_count_of_vacancy (outerSector V A U B d) (fun i => (fanApex V U B d i).isSome=true)
    (by intro j miss; cases eq : fanApex V U B d j with
        | none => simp [outerSector,eq]
        | some w => simp [eq] at miss)
    runs ⟨i,absent⟩
  rw [h.cover noHex av dis] at bound
  omega

theorem representative_count (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H)
    (av : A⊆V) (dis : Disjoint A U) (more : b<A.card) (runs : RunBound V A U B d) :
    A.card=b+1 ∧ ∃a : Fin b ↪ Pt, (∀i,a i∈outerSector V A U B d i) ∧
      (∀i j,i≠j → a i∉outerSector V A U B d j) ∧ ∃z∈A,A \ univ.image a={z} := by
  apply occupied_sector_count A _ (h.cover noHex av dis) h.bs more
  exact fun i t small => runs i t small (fun _ _ => h.all_occupied noHex av dis more runs _)

/-- In the equality case, all points of the next layer are the unique
occupants of individual fan triangles. -/
theorem exact_matching (allOcc : ∀i,(fanApex V U B d i).isSome=true) (small : (layer (core U)).card≤b) :
    (layer (core U)).card=b ∧ univ.image (apexAt V U B d)=layer (core U) ∧
      ∀ i z,z∈layer (core U) → z∈fanTriangle B d i → z=apexAt V U B d i := by
  let f := apexAt V U B d
  have chosen (i) := apexAt_some (allOcc i)
  have spec (i) := fanApex_spec (chosen i)
  have inj : Function.Injective f := by
    intro i j eq
    apply distinct_fan_apexes h.gp h.island h.bi h.bt h.bs h.dc (chosen i)
    exact (chosen j).trans (congrArg some eq.symm)
  have sub : univ.image f⊆layer (core U) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (spec i).1
  have count : (univ.image f).card=b := by simp [card_image_of_injective _ inj]
  have eq := eq_of_subset_of_card_le sub (small.trans_eq count.symm)
  refine ⟨eq ▸ count,eq,?_⟩
  intro i z zc inside
  obtain ⟨j,_,rfl⟩ := mem_image.mp (eq ▸ zc : z∈univ.image f)
  have du := h.island.1 (mem_sdiff.mp h.center_core).1
  have fc := (mem_filter.mp (spec j).1).1
  have same := fan_triangle_unique h.bs h.bt h.gp h.outer_mem du (h.island.1 (mem_sdiff.mp fc).1)
    (fun ed => (mem_sdiff.mp h.dc).2 (ed ▸ (spec j).1))
    h.center_ne_outer (fun k ed => (mem_sdiff.mp fc).2 (ed ▸ h.outer k))
    (h.outer_hull_eq ▸ subset_convexHull ℝ _ (mem_sdiff.mp h.center_core).1) inside (spec j).2.1
  exact congrArg f same.symm

end LayeredFan
end
end ConvexHoles.Hexagon
