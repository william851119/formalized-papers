import ConvexHoles.HexagonVacantPentagon
import ConvexHoles.HexagonFanInterior

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

private theorem listed {n : ℕ} {p : Fin n ↪ Pt} {B : Finset Pt} (image : univ.image p=B) :
    Set.range p=(B:Set Pt) := by
  ext x; simp [←image]

/-- Valtr, Observation 3. Each adjacent pair of triangles based on the
middle layer contains a vertex of the next layer when the ambient set
has no empty hexagon. The triangles use the actual cyclic edges. -/
theorem adjacent_occupied {V U : Finset Pt} (gp : GeneralPosition V) (island : IsIsland V U)
    (none : ∀H : Finset Pt,H.card=6 → ¬IsHole V H)
    {b c : ℕ} [NeZero b] [NeZero c] (bs : 3≤b) (cs : 2≤c)
    (B : Fin b ↪ Pt) (C : Fin c ↪ Pt) (bi : univ.image B=layer U) (ci : univ.image C=layer (core U))
    (bt : PositiveTurns B) (ct : PositiveTurns C) {d : Pt} (dc : d∈core (core U)) (i : Fin b) :
    ∃z∈layer (core U), z∈convexHull ℝ ({d,B i,B (successor i)}:Set Pt) ∨
      z∈convexHull ℝ ({d,B (successor i),B (successor (successor i))}:Set Pt) := by
  by_contra! vacant
  let j := successor i
  let k := successor j
  have two : 2≤b := by omega
  have ib (t) : B t∈layer U := bi ▸ mem_image_of_mem B (mem_univ t)
  have ic (t) : C t∈layer (core U) := ci ▸ mem_image_of_mem C (mem_univ t)
  have cu (t) : C t∈core U := (mem_filter.mp (ic t)).1
  have ub (t) : B t∈V := island.1 (mem_filter.mp (ib t)).1
  have vc (t) : C t∈V := island.1 (mem_sdiff.mp (cu t)).1
  have du := (mem_sdiff.mp dc).1
  have dv := island.1 (mem_sdiff.mp du).1
  have dB (t) : d≠B t := fun h => (mem_sdiff.mp du).2 (h ▸ ib t)
  have dC (t) : d≠C t := fun h => (mem_sdiff.mp dc).2 (h ▸ ic t)
  have BC (t l) : B t≠C l := fun eq => (mem_sdiff.mp (cu l)).2 (eq ▸ ib t)
  have bh : convexHull ℝ (Set.range B)=convexHull ℝ (U:Set Pt) := (listed bi) ▸ layer_hull U
  have ch : convexHull ℝ (Set.range C)=convexHull ℝ (↑(core U):Set Pt) := (listed ci) ▸ layer_hull (core U)
  have dh : d∈convexHull ℝ (Set.range C) := ch ▸ subset_convexHull ℝ _ du
  have positive (t) (x) (xU : x∈core U) : 0<planarOrientation (B t) (B (successor t)) x := by
    apply lt_of_le_of_ne (edge_side two bt t (bh ▸ subset_convexHull ℝ _ (mem_sdiff.mp xU).1))
    exact (orientation_nonzero gp (ub t) (ub _) (island.1 (mem_sdiff.mp xU).1)
      (B.injective.ne (successor_ne two t).symm) (fun eq => (mem_sdiff.mp xU).2 (eq ▸ ib _))
      (fun eq => (mem_sdiff.mp xU).2 (eq ▸ ib _))).symm
  have angle (t) : 0<planarOrientation d (B t) (B (successor t)) := by rw [orientation_cyclic]; exact positive t d du
  have no (t) (empty : ∀z∈Set.range C,z∉convexHull ℝ ({d,B t,B (successor t)}:Set Pt)) :
      ∀l,¬InCone d (B t) (B (successor t)) (C l) := by
    apply fun l => vacant_ray (angle t) (C:=Set.range C)
      (by rintro _ ⟨a,rfl⟩; exact (positive t _ (cu a)).le) empty _ (Set.mem_range_self l)
  obtain ⟨q,h₁,h₂,h₃⟩ := common_face cs ct gp vc dv (ub i) (ub j) (ub k) (dB _) (dB _) (dB _)
    dC (BC _) (BC _) (BC _) dh (angle i) (angle j)
    (no i (by rintro _ ⟨a,rfl⟩; exact (vacant _ (ic a)).1))
    (no j (by rintro _ ⟨a,rfl⟩; exact (vacant _ (ic a)).2))
  have cpos : 0<planarOrientation (C q) (C (successor q)) d := lt_of_le_of_ne (edge_side cs ct q dh)
    (orientation_nonzero gp (vc q) (vc _) dv (C.injective.ne (successor_ne cs q).symm) (dC _).symm (dC _).symm).symm
  have out (t : Fin b) (cone : InCone d (C q) (C (successor q)) (B t)) : planarOrientation (C q) (C (successor q)) (B t)<0 := by
    apply outside_face (C:=Set.range C) (Set.mem_range_self q) (Set.mem_range_self _) dh _
      ((orientation_cyclic d (C q) (C (successor q))).symm ▸ cpos) cone
    intro inside
    have hull := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr (show core U⊆U from sdiff_subset))
    have ex := inter_extremePoints_subset_extremePoints_of_subset hull ⟨ch ▸ inside,(mem_filter.mp (ib t)).2⟩
    exact (mem_sdiff.mp (extremePoints_convexHull_subset ex)).2 (ib t)
  have jk := successor_ne two j
  have ik : k≠i := twice_ne bs i
  obtain ⟨H,size,hole⟩ := vacant_pentagon gp island (ib i) (ib j) (ib k) (cu q) (cu _) dv
    (fun z zc => edge_side cs ct q (ch ▸ subset_convexHull ℝ _ zc))
    (by rintro z (rfl|rfl|e); exact out _ h₁; exact out _ h₂; exact (Set.mem_singleton_iff.mp e) ▸ out _ h₃)
    ⟨positive i _ (cu q),positive i _ (cu _)⟩ ⟨positive j _ (cu q),positive j _ (cu _)⟩
    (edge_orientation two bt i k ik jk) cpos h₁ h₃
  exact none H size hole

end
end ConvexHoles.Hexagon
