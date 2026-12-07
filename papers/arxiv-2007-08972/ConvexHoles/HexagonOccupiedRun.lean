import ConvexHoles.HexagonRunPoints
import ConvexHoles.HexagonViewedChain
import ConvexHoles.HexagonPentagonCore

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical Fin.NatCast
noncomputable section

structure OccupiedRun {b c : ℕ} [NeZero b] [NeZero c] {V U : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d) (i : Fin b) (n : ℕ) : Prop where
  size : 2≤n
  short : n<b
  occ : ∀k<n,(fanApex V U B d (i+(k:Fin b))).isSome=true

namespace OccupiedRun
variable {b c : ℕ} [NeZero b] [NeZero c] {V U : Finset Pt} {B : Fin b ↪ Pt} {C : Fin c ↪ Pt}
  {d : Pt} {h : LayeredFan V U B C d} {i : Fin b} {n : ℕ} (run : OccupiedRun h i n)
local notation "Q" => runBase B i
local notation "P" => runApex V U B d i
include run

theorem next (k : ℕ) : successor (i+(k:Fin b))=i+((k+1:ℕ):Fin b) := by
  rw [successor_add (le_trans (by decide : 2≤3) h.bs),Nat.cast_add,Nat.cast_one,add_assoc]

theorem positions {j k : ℕ} (j₀ : j≤n) (k₀ : k≤n) (eq : i+(j:Fin b)=i+(k:Fin b)) : j=k := by
  have v := congrArg Fin.val (add_left_cancel eq)
  change j%b=k%b at v
  rwa [Nat.mod_eq_of_lt (j₀.trans_lt run.short),Nat.mod_eq_of_lt (k₀.trans_lt run.short)] at v

theorem spec (k) (hk : k<n) : IsFanApex V U B d (i+(k:Fin b)) (P k) :=
  fanApex_spec (apexAt_some (run.occ k hk))

theorem apex_layer (k) (hk : k<n) : P k∈layer (core U) := (run.spec k hk).1

theorem apex_core (k) (hk : k<n) : P k∈core U := (mem_filter.mp (run.apex_layer k hk)).1

theorem base_mem (k : ℕ) : Q k∈U := (mem_filter.mp (h.outer _)).1

theorem apex_mem (k) (hk : k<n) : P k∈U := (mem_sdiff.mp (run.apex_core k hk)).1

theorem base_ne_apex (j k) (hk : k<n) : Q j≠P k := fun eq =>
  (mem_sdiff.mp (run.apex_core k hk)).2 (eq ▸ h.outer _)

theorem apex_inj {j k} (hj : j<n) (hk : k<n) (eq : P j=P k) : j=k :=
  run.positions hj.le hk.le (distinct_fan_apexes h.gp h.island h.bi h.bt h.bs h.dc
    (apexAt_some (run.occ j hj)) ((apexAt_some (run.occ k hk)).trans (congrArg some eq.symm)))

theorem base_inj {j k} (hj : j≤n) (hk : k≤n) (eq : Q j=Q k) : j=k := run.positions hj hk (B.injective eq)

theorem base_turn (j k) (hk : k<n) : 0<planarOrientation (Q j) (Q (j+1)) (P k) := by
  change 0<planarOrientation _ (B (i+((j+1:ℕ):Fin b))) _
  rw [←run.next]
  exact h.outer_pos _ (run.apex_core k hk)

theorem base_center (j) : 0<planarOrientation d (Q j) (Q (j+1)) := by
  rw [orientation_cyclic]
  change 0<planarOrientation _ (B (i+((j+1:ℕ):Fin b))) _
  rw [←run.next]
  exact h.outer_pos _ h.center_core

theorem radial (j) (hj : j<n) : 0<planarOrientation d (Q j) (P j) ∧ 0<planarOrientation d (P j) (Q (j+1)) := by
  obtain ⟨one,_,two⟩ := h.apex_signs _ (run.spec j hj)
  rw [run.next] at two
  exact ⟨one,orientation_cyclic _ d (P j) ▸ two⟩

theorem full_base_turn (j k l) (jk : j<k) (kl : k<l) (ln : l≤n) : 0<planarOrientation (Q j) (Q k) (Q l) := by
  have turns := consecutive_turns (m:=n+1) run.short h.bt i
  exact turns ⟨j,by omega⟩ ⟨k,by omega⟩ ⟨l,by omega⟩ jk kl

theorem apex_outside (j k l) (hj : j<n) (hk : k<n) (hl : l<n) (jk : j≠k) (jl : j≠l) :
    P j∉convexHull ℝ ({d,P k,P l}:Set Pt) := by
  exact extreme_outside_triangle (layer_convex (core U)) (run.apex_layer j hj) h.center_hull
    (run.apex_layer k hk) (run.apex_layer l hl) (fun eq => (mem_sdiff.mp h.dc).2 (eq ▸ run.apex_layer j hj))
    (fun eq => jl (run.apex_inj hj hl eq)) (fun eq => jk (run.apex_inj hj hk eq))

theorem geometry (first : P 0∈convexHull ℝ ({Q 0,Q 1,P 1}:Set Pt))
    (last : P (n-1)∈convexHull ℝ ({Q (n-1),Q n,P (n-2)}:Set Pt)) : RunChainGeometry n Q P := by
  refine ⟨run.size,first,?_,?_,fun j k _ hk => run.base_turn j k hk⟩
  · intro j eq
    rw [show j+1=n-1 from by omega,show j=n-2 from by omega]
    exact last
  · intro j hj next
    have prev : j-1+1=j := by omega
    have bef := (run.radial (j-1) (by omega)).2
    rw [prev] at bef
    have triangle := (run.spec j (by omega)).2.1
    unfold fanTriangle at triangle
    rw [run.next] at triangle
    exact apex_neighbor_hull triangle bef (run.radial j (by omega)).1 (run.radial j (by omega)).2
      (run.radial (j+1) next).1 (run.apex_outside j (j-1) (j+1) (by omega) (by omega) next (by omega) (by omega))

end OccupiedRun
end
end ConvexHoles.Hexagon
