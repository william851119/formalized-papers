import ConvexHoles.HexagonLayerApex
import ConvexHoles.HexagonAdjacent

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

def fanTriangle {n : ℕ} [NeZero n] (B : Fin n → Pt) (d : Pt) (i : Fin n) :=
  convexHull ℝ ({d,B i,B (successor i)}:Set Pt)

def IsFanApex {n : ℕ} [NeZero n] (V U : Finset Pt) (B : Fin n→Pt) (d : Pt) (i : Fin n) (w : Pt) :=
  w∈layer (core U) ∧ w∈fanTriangle B d i ∧ IsHole V ({B i,B (successor i),w}:Finset Pt)

/-- Valtr's cᵢ is defined exactly in occupied fan triangles. -/
def fanApex {n : ℕ} [NeZero n] (V U : Finset Pt) (B : Fin n → Pt) (d : Pt) (i : Fin n) : Option Pt :=
  if h : ∃w,IsFanApex V U B d i w then some h.choose else none

theorem fanApex_spec {n : ℕ} [NeZero n] {V U : Finset Pt} {B : Fin n→Pt} {d w : Pt} {i : Fin n}
    (chosen : fanApex V U B d i=some w) : IsFanApex V U B d i w := by
  unfold fanApex at chosen
  split at chosen
  · rename_i h; exact Option.some.inj chosen ▸ h.choose_spec
  · contradiction

/-- The outer vertices counted by one three-sector; it is empty if its
fan triangle contains no suitable apex. -/
def outerSector {n : ℕ} [NeZero n] (V A U : Finset Pt) (B : Fin n→Pt) (d : Pt) (i : Fin n) : Finset Pt :=
  match fanApex V U B d i with
  | none => ∅
  | some w => A.filter (·∈threeSector (B (successor i)) w (B i))

theorem fanApex_occupied {n : ℕ} [NeZero n] {V U : Finset Pt} (gp : GeneralPosition V)
    (island : IsIsland V U) {B : Fin n ↪ Pt} (bi : univ.image B=layer U)
    (bt : PositiveTurns B) (size : 2≤n) {d : Pt} (dc : d∈core (core U)) (i : Fin n) :
    (fanApex V U B d i).isSome=true ↔ ∃w∈layer (core U),w∈fanTriangle B d i := by
  have ib (k) : B k∈layer U := bi ▸ mem_image_of_mem B (mem_univ k)
  have range : Set.range B=(layer U:Set Pt) := by ext x; simp [←bi]
  have side (z) (zc : z∈core U) : 0≤planarOrientation (B i) (B (successor i)) z := by
    apply edge_side size bt i
    rw [range,layer_hull]
    exact subset_convexHull ℝ _ (mem_sdiff.mp zc).1
  have du := (mem_sdiff.mp dc).1
  have dd (k) : B k≠d := fun e => (mem_sdiff.mp du).2 (e ▸ ib k)
  have area := lt_of_le_of_ne (side d du) (orientation_nonzero gp
    (island.1 (mem_filter.mp (ib i)).1) (island.1 (mem_filter.mp (ib _)).1)
    (island.1 (mem_sdiff.mp du).1) (B.injective.ne (successor_ne size i).symm) (dd _) (dd _)).symm
  have perm : ({d,B i,B (successor i)}:Set Pt)={B i,B (successor i),d} := by ext z; simp; tauto
  constructor
  · unfold fanApex
    split
    · rename_i h
      obtain ⟨w,hw⟩ := h
      exact fun _ => ⟨w,hw.1,hw.2.1⟩
    · simp
  · intro occ
    obtain ⟨w,wc,win,hole⟩ := layer_apex gp island (ib i) (ib _) dc area side (by simpa [fanTriangle,perm] using occ)
    have h : ∃w,IsFanApex V U B d i w := ⟨w,wc,by simpa [fanTriangle,perm] using win,hole⟩
    simp [fanApex,h]

theorem distinct_fan_apexes {n : ℕ} [NeZero n] {V U : Finset Pt} (gp : GeneralPosition V)
    (island : IsIsland V U) {B : Fin n ↪ Pt} (bi : univ.image B=layer U)
    (bt : PositiveTurns B) (size : 3≤n) {d : Pt} (dc : d∈core (core U)) {i j : Fin n} {w : Pt}
    (first : fanApex V U B d i=some w) (second : fanApex V U B d j=some w) : i=j := by
  have hw := fanApex_spec first
  have weak := (mem_filter.mp hw.1).1
  have du := (mem_sdiff.mp dc).1
  have ib (k) : B k∈layer U := bi ▸ mem_image_of_mem B (mem_univ k)
  apply fan_triangle_unique size bt gp (fun k => island.1 (mem_filter.mp (ib k)).1)
    (island.1 (mem_sdiff.mp du).1) (island.1 (mem_sdiff.mp weak).1)
    (fun e => (mem_sdiff.mp dc).2 (e ▸ hw.1))
    (fun k e => (mem_sdiff.mp du).2 (e ▸ ib k))
    (fun k e => (mem_sdiff.mp weak).2 (e ▸ ib k)) _ hw.2.1 (fanApex_spec second).2.1
  have range : Set.range B=(layer U:Set Pt) := by ext z; simp [←bi]
  rw [range,layer_hull]
  exact subset_convexHull ℝ _ (mem_sdiff.mp du).1

end
end ConvexHoles.Hexagon
