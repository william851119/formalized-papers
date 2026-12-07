import ConvexHoles.HexagonFiveBlock

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical Fin.NatCast
noncomputable section

def runIndex {m n : ℕ} [NeZero n] (room : m≤n) (i : Fin n) : Fin m ↪ Fin n where
  toFun k := i+(k.val:Fin n)
  inj' := by
    intro j k eq
    have same : (j.val:Fin n)=(k.val:Fin n) := add_left_cancel eq
    have vals := congrArg Fin.val same
    change j.val%n=k.val%n at vals
    rwa [Nat.mod_eq_of_lt (j.isLt.trans_le room),Nat.mod_eq_of_lt (k.isLt.trans_le room),←Fin.ext_iff] at vals

theorem runIndex_next {m n : ℕ} [NeZero n] (size : 2≤n) (room : m+1≤n) (i : Fin n) (k : Fin m) :
    runIndex room i k.succ=successor (runIndex room i k.castSucc) := by
  rw [successor_add size]
  change i+((k.val+1:ℕ):Fin n)=i+(k.val:Fin n)+1
  rw [Nat.cast_add,Nat.cast_one,add_assoc]

namespace LayeredFan
variable {b c : ℕ} [NeZero b] [NeZero c] {V U : Finset Pt} {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt}
variable (h : LayeredFan V U B C d)
include h

def apexList (occ : ∀i,(fanApex V U B d i).isSome=true) : Fin b ↪ Pt where
  toFun := apexAt V U B d
  inj' := by
    intro i j eq
    exact distinct_fan_apexes h.gp h.island h.bi h.bt h.bs h.dc (apexAt_some (occ i))
      ((apexAt_some (occ j)).trans (congrArg some eq.symm))

def pentagon (room : 6≤b) (occ : ∀i,(fanApex V U B d i).isSome=true) (i : Fin b) :
    Fin 5 ↪ Pt := (runIndex (by omega) i).trans (h.apexList occ)

theorem window_turns (room : 6≤b) (occ : ∀i,(fanApex V U B d i).isSome=true)
    (small : (layer (core U)).card≤b) (i : Fin b) : PositiveTurns (h.pentagon room occ i) := by
  have count : c=b := by
    have im := congrArg Finset.card h.ci
    simpa [card_image_of_injective _ C.injective,(h.exact_matching occ small).1] using im
  obtain ⟨q,eq⟩ := h.apex_run occ small i
  have re : (h.pentagon room occ i : Fin 5→Pt)=(fun t => C (q+(t.val:Fin c))) := by
    funext t; exact (eq t.val).symm
  rw [re]
  exact consecutive_turns (by omega) h.ct q

theorem exists_window_center (room : 6≤b) (occ : ∀i,(fanApex V U B d i).isSome=true)
    (small : (layer (core U)).card≤b) (i : Fin b)
    (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H) :
    ∃d'∈core (core U),d'∈convexHull ℝ (Set.range (h.pentagon room occ i)) := by
  obtain ⟨q,eq⟩ := h.apex_run occ small i
  apply pentagon_core_point h.gp h.island noHex h.dc _ (fun t => (fanApex_spec (apexAt_some (occ _))).1) (h.window_turns room occ small i)
  intro t
  change 0<planarOrientation (apexAt V U B d (i+(t.val:Fin b))) (apexAt V U B d (i+((t.val+1:ℕ):Fin b))) d
  rw [←eq t.val,←eq (t.val+1),Nat.cast_add,Nat.cast_one,←add_assoc,←successor_add h.cs]
  exact (h.edge_data _).1

def block (room : 6≤b) (occ : ∀i,(fanApex V U B d i).isSome=true)
    (small : (layer (core U)).card≤b) (i : Fin b)
    (center : d∈convexHull ℝ (Set.range (h.pentagon room occ i))) : FiveBlock V U d where
  s := 1
  sign := Or.inl rfl
  p := (runIndex room i).trans B
  q := h.pentagon room occ i
  gp := h.gp
  island := h.island
  dc := h.dc
  outer := fun k => h.outer _
  inner := fun k => (fanApex_spec (apexAt_some (occ _))).1
  base := by
    intro k x xu
    change 0≤sArea 1 (B (runIndex room i k.castSucc)) (B (runIndex room i k.succ)) x
    rw [runIndex_next (le_trans (by decide : 2≤3) h.bs)]
    simpa [sArea] using edge_side (le_trans (by decide : 2≤3) h.bs) h.bt (runIndex room i k.castSucc)
      (h.outer_hull_eq ▸ (subset_convexHull ℝ (U:Set Pt) xu))
  tri := by
    intro k
    change _∈convexHull ℝ ({d,B (runIndex room i k.castSucc),B (runIndex room i k.succ)}:Set Pt)
    rw [runIndex_next (le_trans (by decide : 2≤3) h.bs)]
    exact (fanApex_spec (apexAt_some (occ _))).2.1
  unique := by
    intro j k diff inside
    have eq := runIndex_next (le_trans (by decide : 2≤3) h.bs) room i j
    change h.pentagon room occ i k∈convexHull ℝ ({d,B (runIndex room i j.castSucc),B (runIndex room i j.succ)}:Set Pt) at inside
    rw [eq] at inside
    have same := (h.exact_matching occ small).2.2 (runIndex room i j.castSucc) _
      (fanApex_spec (apexAt_some (occ _))).1 inside
    exact diff ((h.pentagon room occ i).injective same.symm)
  center := center

theorem block_aperture {room : 6≤b} {occ : ∀i,(fanApex V U B d i).isSome=true}
    {small : (layer (core U)).card≤b} {i : Fin b} {cen : d∈convexHull ℝ (Set.range (h.pentagon room occ i))}
    {A : Finset Pt} {x : Pt} (xa : x∈A) (j : Fin 5) :
    (h.block room occ small i cen).aperture j x ↔ x∈outerSector V A U B d (i+(j.val:Fin b)) := by
  change (0<sArea 1 (B (runIndex room i j.succ)) _ x ∧ 0<sArea 1 (B (runIndex room i j.succ)) _ x ∧ _) ↔ _
  rw [runIndex_next (le_trans (by decide : 2≤3) h.bs)]
  simp [outerSector,apexAt_some (occ _),threeSector,sArea,xa,block,pentagon,apexList,runIndex]

end LayeredFan
end
end ConvexHoles.Hexagon
