import ConvexHoles.HexagonLayersData
import ConvexHoles.HexagonSupportPair

namespace ConvexHoles.Hexagon.LayeredFan
open Finset
open scoped Classical
noncomputable section

variable {b c : ℕ} [NeZero b] [NeZero c] {V U A : Finset Pt}
  {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
include h

theorem support_side (i : Fin b) {x : Pt} (xu : x∈U) :
    0≤planarOrientation (B i) (B (successor i)) x :=
  edge_side (le_trans (by decide : 2≤3) h.bs) h.bt i (h.outer_hull_eq ▸ subset_convexHull ℝ _ xu)

/-- The actual two-point face of the second layer has exactly three outer
vertices strictly beyond its supporting line. -/
theorem support_triple (shell : U=Valtr.extra V A) (av : A⊆V) (outer : ConvexPosition A)
    (minimal : ∀Z⊆V,Z.card=A.card → ConvexPosition Z →
      (Valtr.extra V A).card≤(Valtr.extra V Z).card) (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H)
    (i : Fin b) : (A.filter (fun x => planarOrientation (B i) (B (successor i)) x<0)).card=3 := by
  let u := B i
  let v := B (successor i)
  let f : Pt →ₗ[ℝ] ℝ := (v 1-u 1) • (EuclideanSpace.proj 0).toLinearMap -
    (v 0-u 0) • (EuclideanSpace.proj 1).toLinearMap
  have calcArea (x : Pt) : planarOrientation u v x=f u-f x := by
    change _=(v 1-u 1)*u 0-(v 0-u 0)*u 1-((v 1-u 1)*x 0-(v 0-u 0)*x 1)
    unfold planarOrientation; ring
  have nz : f≠0 := by
    intro zero
    have pos := h.outer_pos i h.center_core
    change 0<planarOrientation u v d at pos
    simp [calcArea,zero] at pos
  have uv : u≠v := B.injective.ne (successor_ne (le_trans (by decide : 2≤3) h.bs) i).symm
  have flat : f v=f u := by have eq := calcArea v; rw [orientation_right] at eq; linarith
  have pair : ({u,v}:Finset Pt)⊆U.filter (fun x => f x=f u) := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_filter.mpr ⟨(mem_filter.mp (h.outer i)).1,rfl⟩
    · rw [mem_singleton.mp hz]
      exact mem_filter.mpr ⟨(mem_filter.mp (h.outer _)).1,flat⟩
  have exactPair : (U.filter (fun x => f x=f u)).card=2 :=
    le_antisymm (plane_card_le h.gp h.island.1 f nz _) (by simpa [uv] using card_le_card pair)
  have weak (x) (xu : x∈U) : f x≤f u := sub_nonneg.mp (calcArea x ▸ h.support_side i xu)
  have result := three_beyond_support h.gp av outer minimal noHex f nz (f u) (shell ▸ weak) (shell ▸ exactPair)
  change (A.filter (fun x => planarOrientation u v x<0)).card=3
  simpa only [calcArea,sub_neg] using result

/-- The one-sector base case in the original configuration. -/
theorem single_bound (shell : U=Valtr.extra V A) (av : A⊆V) (outer : ConvexPosition A)
    (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H) (i : Fin b) :
    (outerSector V A U B d i).card≤2 := by
  cases pick : fanApex V U B d i with
  | none => simp [outerSector,pick]
  | some p =>
    obtain ⟨hp,_,hole⟩ := fanApex_spec pick
    have pc := (mem_filter.mp hp).1
    have pos := orientation_cyclic (B i) (B (successor i)) p ▸ h.outer_pos i pc
    have perm : ({B (successor i),p,B i}:Finset Pt)={B i,B (successor i),p} := by ext z; simp; tauto
    have inside {z} (mem : z∈U) := (Valtr.extra_mem.mp (shell ▸ mem)).2.1
    by_contra! many
    have large : 3≤(A.filter (·∈threeSector (B (successor i)) p (B i))).card := by
      simp only [outerSector,pick] at many
      omega
    obtain ⟨H,n,e⟩ := triangle_sector_hole h.gp av outer pos (perm ▸ hole) (by
      rintro z (rfl|rfl|eq)
      · exact inside (mem_filter.mp (h.outer _)).1
      · exact inside (mem_sdiff.mp pc).1
      · exact (Set.mem_singleton_iff.mp eq) ▸ inside (mem_filter.mp (h.outer _)).1)
      (fun _ hz => h.support_side i (shell.symm ▸ hz)) large
    exact noHex H n e

end
end ConvexHoles.Hexagon.LayeredFan
