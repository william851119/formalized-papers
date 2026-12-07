import ConvexHoles.HexagonOccupiedRun
import ConvexHoles.HexagonApexTurn

namespace ConvexHoles.Hexagon.OccupiedRun
open Finset
open scoped Classical Fin.NatCast
noncomputable section

theorem local_turn {b c : ℕ} [NeZero b] [NeZero c] {V U : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} {h : LayeredFan V U B C d}
    {i : Fin b} {n : ℕ} (run : OccupiedRun h i n) (j : ℕ) (before : 0<j) (after : j+1<n) :
    0<planarOrientation (runApex V U B d i (j-1)) (runApex V U B d i j) (runApex V U B d i (j+1)) := by
  let Q := runBase B i
  let P := runApex V U B d i
  let L := [d,Q j,Q (j+1),P (j-1),P j,P (j+1),Q (j-1),Q (j+2)]
  have prev : j-1+1=j := by omega
  have dQ (k) : d≠Q k := h.center_ne_outer _
  have dP (k) (hk : k<n) : d≠P k := fun eq => (mem_sdiff.mp h.dc).2 (eq ▸ run.apex_layer k hk)
  have bb {s t} (hs : s≤n) (ht : t≤n) (ne : s≠t) : Q s≠Q t := fun eq => ne (run.base_inj hs ht eq)
  have qq {s t} (hs : s<n) (ht : t<n) (ne : s≠t) : P s≠P t := fun eq => ne (run.apex_inj hs ht eq)
  have bp (s t) (ht : t<n) : Q s≠P t := run.base_ne_apex s t ht
  have nd : L.Nodup := by
    simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true,true_and]
    repeat' apply And.intro
    all_goals first | exact dQ _ | exact dP _ (by omega) | exact bp _ _ (by omega) |
      exact (bp _ _ (by omega)).symm | exact bb (by omega) (by omega) (by omega) | exact qq (by omega) (by omega) (by omega)
  have bm (k) : Q k∈V := h.island.1 (run.base_mem k)
  have pm (k) (hk : k<n) : P k∈V := h.island.1 (run.apex_mem k hk)
  have members (z) (hz : z∈L) : z∈V := by
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h.center_mem,bm _,bm _,pm _ (by omega),pm _ (by omega),pm _ after,bm _,bm _]
  let E : Fin 8 ↪ ↥V := ⟨fun k => ⟨L.get k,members _ (List.get_mem ..)⟩,
    fun a b eq => nd.get_inj_iff.mp (congrArg (fun z : ↥V => z.val) eq)⟩
  let pt (k : Fin 8) := (E k).val
  have real : extendSigns (RealSigns E)=RealSigns E := by funext a b c; exact extendSigns_sound V h.gp E a b c
  have no (z a b c : Fin 8) (bad : pt z∉convexHull ℝ ({pt a,pt b,pt c}:Set Pt)) :
      ¬InTriangleCertificate (RealSigns E) z a b c := by
    rintro ⟨area,one,two,three⟩
    exact bad ((mem_triangle_iff_sides (of_decide_eq_true area)).mpr
      ⟨(of_decide_eq_true one).le,(of_decide_eq_true two).le,(of_decide_eq_true three).le⟩)
  have endBase (l) (hl : l<n) : 0<planarOrientation (Q (j-1)) (Q j) (P l) := by
    simpa only [prev] using run.base_turn (j-1) l hl
  have firstRad : 0<planarOrientation d (P (j-1)) (Q j) := by simpa only [prev] using (run.radial (j-1) (by omega)).2
  have firstBase : 0<planarOrientation d (Q (j-1)) (Q j) := by simpa only [prev] using run.base_center (j-1)
  have rotate (a b c : Pt) : ({a,b,c}:Set Pt)={c,a,b} := by ext z; simp; tauto
  apply of_decide_eq_true (p:=0<planarOrientation (P (j-1)) (P j) (P (j+1)))
  apply consecutive_apex_turn h.gp E <;> rw [real]
  · exact ⟨decide_eq_true (run.full_base_turn (j-1) j (j+1) (by omega) (by omega) (by omega)),
      decide_eq_true (run.full_base_turn (j-1) j (j+2) (by omega) (by omega) (by omega)),
      decide_eq_true (run.full_base_turn (j-1) (j+1) (j+2) (by omega) (by omega) (by omega)),
      decide_eq_true (run.full_base_turn j (j+1) (j+2) (by omega) (by omega) (by omega))⟩
  · exact ⟨decide_eq_true (endBase (j-1) (by omega)),decide_eq_true (endBase (j+1) after),
      decide_eq_true (run.base_turn j (j-1) (by omega)),decide_eq_true (run.base_turn j j (by omega)),
      decide_eq_true (run.base_turn j (j+1) after),decide_eq_true (run.base_turn (j+1) (j+1) after)⟩
  · exact ⟨decide_eq_true firstBase,decide_eq_true (run.radial (j-1) (by omega)).1,decide_eq_true firstRad,
      decide_eq_true (run.base_center j),decide_eq_true (run.radial j (by omega)).1,
      decide_eq_true (run.radial j (by omega)).2,decide_eq_true (run.radial (j+1) after).1,
      decide_eq_true (run.radial (j+1) after).2⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply no 3 0 4 5
      exact run.apex_outside (j-1) j (j+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    · apply no 3 5 4 0
      change P (j-1)∉convexHull ℝ ({P (j+1),P j,d}:Set Pt)
      rw [rotate _ _ d]
      exact run.apex_outside (j-1) (j+1) j (by omega) (by omega) (by omega) (by omega) (by omega)
    · apply no 4 0 3 5
      exact run.apex_outside j (j-1) (j+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    · apply no 4 5 3 0
      change P j∉convexHull ℝ ({P (j+1),P (j-1),d}:Set Pt)
      rw [rotate _ _ d]
      exact run.apex_outside j (j+1) (j-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    · apply no 5 0 3 4
      exact run.apex_outside (j+1) (j-1) j (by omega) (by omega) (by omega) (by omega) (by omega)
    · apply no 5 4 3 0
      change P (j+1)∉convexHull ℝ ({P j,P (j-1),d}:Set Pt)
      rw [rotate _ _ d]
      exact run.apex_outside (j+1) j (j-1) (by omega) (by omega) (by omega) (by omega) (by omega)

end
end ConvexHoles.Hexagon.OccupiedRun
