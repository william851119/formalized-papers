import ConvexHoles.HexagonRunTurns
import ConvexHoles.HexagonChainReplacement
import ConvexHoles.HexagonFanSupport

namespace ConvexHoles.Hexagon.LayeredFan
open Finset
open scoped Classical Fin.NatCast
noncomputable section

/-- In the two nonconvex endpoint cases of Valtr's Lemma 2, replace the
outer vertices of the run by its n apices and two bounding B vertices. -/
theorem run_chain_convex {b c : ℕ} [NeZero b] [NeZero c] {V U A : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
    (shell : U=Valtr.extra V A) (av : A⊆V) (outer : ConvexPosition A)
    (i : Fin b) (n : ℕ) (size : 2≤n) (short : n<b)
    (occ : ∀k<n,(fanApex V U B d (i+(k:Fin b))).isSome=true)
    (first : runApex V U B d i 0∈convexHull ℝ ({runBase B i 0,runBase B i 1,runApex V U B d i 1}:Set Pt))
    (last : runApex V U B d i (n-1)∈convexHull ℝ
      ({runBase B i (n-1),runBase B i n,runApex V U B d i (n-2)}:Set Pt)) :
    ∃H : Finset Pt,H.card=n+2 ∧ H⊆V ∧ (H:Set Pt)⊆convexHull ℝ (A:Set Pt) ∧
      Disjoint A H ∧ ConvexPosition ((A \ sectorRun (outerSector V A U B d) i n)∪H) := by
  let run : OccupiedRun h i n := ⟨size,short,occ⟩
  let Q := runBase B i
  let P := runApex V U B d i
  let G := runVertices n Q P
  let R := A \ sectorRun (outerSector V A U B d) i n
  have geom := run.geometry first last
  have subsetU : G⊆U := by
    intro z hz
    rcases mem_runVertices.mp hz with rfl|rfl|⟨j,hj,rfl⟩
    exacts [run.base_mem 0,run.base_mem n,run.apex_mem j hj]
  have inside {z} (hz : z∈U) := (Valtr.extra_mem.mp (shell ▸ hz)).2.1
  have disj {z} (hz : z∈U) := (Valtr.extra_mem.mp (shell ▸ hz)).2.2
  have ends : Q 0≠Q n := fun eq => (by omega : 0≠n) (run.base_inj (by omega) le_rfl eq)
  have bp (j) (hj : j<n) := And.intro (run.base_ne_apex 0 j hj) (run.base_ne_apex n j hj)
  refine ⟨G,card_runVertices (fun _ _ a b eq => run.apex_inj a b eq) ends bp,subsetU.trans h.island.1,
    fun _ hz => inside (subsetU hz),Finset.disjoint_left.mpr (fun _ ha hz => disj (subsetU hz) ha),?_⟩
  apply convex_run_replacement size outer (show R⊆A from sdiff_subset) (layer_convex (core U))
    run.apex_layer (fun _ hz => inside (subsetU hz)) bp run.local_turn
  intro x obs
  let D := insert x U
  have uD : U⊆D := subset_insert ..
  have xv : x∈V := obs.elim (fun r => av (mem_sdiff.mp r).1)
    (fun edge => edge.elim (fun eq => eq ▸ h.island.1 (run.base_mem 0)) (fun eq => eq ▸ h.island.1 (run.base_mem n)))
  have dv : D⊆V := insert_subset xv h.island.1
  have xd : x∈D := mem_insert_self ..
  have bd (k) : Q k∈D := uD (run.base_mem k)
  have pd (k) (hk : k<n) : P k∈D := uD (run.apex_mem k hk)
  have xp (k) (hk : k<n) : x≠P k := by
    rcases obs with r|eq|eq
    · exact fun e => disj (run.apex_mem k hk) (show P k∈A from e ▸ (mem_sdiff.mp r).1)
    · exact eq ▸ run.base_ne_apex 0 k hk
    · exact eq ▸ run.base_ne_apex n k hk
  have ext : x∈(convexHull ℝ (D:Set Pt)).extremePoints ℝ := by
    rcases obs with r|edge
    · have xa := (mem_sdiff.mp r).1
      have sub : (D:Set Pt)⊆convexHull ℝ (A:Set Pt) := by
        intro z hz
        exact (mem_insert.mp hz).elim (fun e => e ▸ subset_convexHull ℝ _ xa) inside
      exact inter_extremePoints_subset_extremePoints_of_subset (convexHull_min sub (convex_convexHull ℝ _))
        ⟨subset_convexHull ℝ _ xd,outer x xa⟩
    · have ex : x∈layer U := edge.elim (fun e => e ▸ h.outer _) (fun e => e ▸ h.outer _)
      have eq : D=U := insert_eq_of_mem (mem_filter.mp ex).1
      rw [eq]; exact (mem_filter.mp ex).2
  obtain ⟨s,order⟩ := view_from_extreme xd ext ⟨P 0,mem_erase.mpr ⟨(xp 0 (by omega)).symm,pd 0 (by omega)⟩⟩
  have xb' (k : ℕ) (pos : 0<k) (kn : k<n) : x≠Q k := by
    rcases obs with r|eq|eq
    · exact fun e => disj (run.base_mem k) (show Q k∈A from e ▸ (mem_sdiff.mp r).1)
    · exact fun e => (by omega : 0≠k) (run.base_inj (by omega) kn.le (eq.symm.trans e))
    · exact fun e => kn.ne' (run.base_inj le_rfl kn.le (eq.symm.trans e))
  apply geom.view (generalPosition_subset h.gp dv) xd (fun k _ => bd k) pd
    (fun j k _ hk => run.base_ne_apex j k hk) (fun _ _ a b ne eq => ne (run.apex_inj a b eq)) xp xb' s order
  · intro k hk xa xb cone
    have outside : x∉convexHull ℝ ({P k,Q k,Q (k+1)}:Set Pt) := by
      intro mem
      have sub : ({P k,Q k,Q (k+1)}:Set Pt)⊆(D:Set Pt) := by
        rintro z (rfl|rfl|e)
        exacts [pd k hk,bd k,Set.mem_singleton_iff.mp e ▸ bd (k+1)]
      have bad := extremePoints_convexHull_subset
        (inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono (𝕜:=ℝ) sub) ⟨mem,ext⟩)
      rcases bad with yes|yes|yes
      · exact xp k hk yes
      · exact xa yes
      · exact xb (Set.mem_singleton_iff.mp yes)
    have pos : 0<planarOrientation (P k) (Q k) (Q (k+1)) := by rw [orientation_cyclic]; exact run.base_turn k k hk
    have sec := (sector_iff_cone pos outside).mpr cone
    rcases obs with r|edge
    · apply (mem_sdiff.mp r).2
      apply mem_biUnion.mpr ⟨k,mem_range.mpr hk,?_⟩
      simp only [outerSector,apexAt_some (occ k hk),run.next,mem_filter]
      exact ⟨(mem_sdiff.mp r).1,sec⟩
    · have xu : x∈U := edge.elim (fun eq => eq ▸ run.base_mem 0) (fun eq => eq ▸ run.base_mem n)
      have side := h.support_side (i+(k:Fin b)) xu
      rw [run.next] at side
      have right := sec.2.1
      change 0<planarOrientation (Q (k+1)) (Q k) x at right
      rw [orientation_cyclic,orientation_swap] at right
      exact (not_lt_of_ge side) (neg_pos.mp right)

end
end ConvexHoles.Hexagon.LayeredFan
