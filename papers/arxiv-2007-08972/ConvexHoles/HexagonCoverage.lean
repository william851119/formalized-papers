import ConvexHoles.HexagonVacancy

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

theorem successor_surjective {n : ℕ} [NeZero n] : Function.Surjective (successor (n:=n)) := by
  intro i
  by_cases z : i.val=0
  · let t : Fin n := ⟨n-1,by have := NeZero.pos n; omega⟩
    have last : ¬t.val+1<n := by dsimp [t]; omega
    exact ⟨t,Fin.ext (by simp [successor,last,z])⟩
  · let t : Fin n := ⟨i.val-1,by omega⟩
    have eq : t.val+1=i.val := by dsimp [t]; omega
    have small : t.val+1<n := eq ▸ i.isLt
    exact ⟨t,Fin.ext (by simp [successor,small,eq])⟩

theorem LayeredFan.adjacent_apexes {b c : ℕ} [NeZero b] [NeZero c] {V U : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
    (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H) (i : Fin b) :
    (fanApex V U B d i).isSome=true ∨ (fanApex V U B d (successor i)).isSome=true := by
  obtain ⟨w,wc,left|right⟩ := adjacent_occupied h.gp h.island noHex h.bs h.cs B C h.bi h.ci h.bt h.ct h.dc i
  · exact Or.inl ((fanApex_occupied h.gp h.island h.bi h.bt (le_trans (by decide : 2≤3) h.bs) h.dc i).mpr ⟨w,wc,left⟩)
  · exact Or.inr ((fanApex_occupied h.gp h.island h.bi h.bt (le_trans (by decide : 2≤3) h.bs) h.dc _).mpr ⟨w,wc,right⟩)

/-- Every original point outside the middle-layer island belongs to an
occupied three-sector. Vacant sectors and their successor/predecessor are
computed from the actual finite configuration. -/
theorem LayeredFan.cover {b c : ℕ} [NeZero b] [NeZero c] {V U : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
    (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H)
    {A : Finset Pt} (av : A⊆V) (dis : Disjoint A U) :
    univ.biUnion (outerSector V A U B d)=A := by
  ext x
  rw [mem_biUnion]
  constructor
  · rintro ⟨i,_,xi⟩
    cases eq : fanApex V U B d i with
    | none => simp [outerSector,eq] at xi
    | some w => exact (mem_filter.mp (by simpa [outerSector,eq] using xi)).1
  · intro xa
    have xU := Finset.disjoint_left.mp dis xa
    have xv := av xa
    have ray_B := fan_ray h.gp h.outer_mem h.center_mem xv (fun e => xU (e ▸ (mem_sdiff.mp h.center_core).1))
      h.center_ne_outer (fun i e => xU (e ▸ (mem_filter.mp (h.outer i)).1))
      (h.outer_hull_eq ▸ subset_convexHull ℝ _ (mem_sdiff.mp h.center_core).1)
    obtain ⟨i,ray⟩ := ray_B
    cases eq : fanApex V U B d i with
    | some w =>
      have spec := fanApex_spec eq
      have side := outside_face (C:=(U:Set Pt)) (mem_filter.mp (h.outer i)).1 (mem_filter.mp (h.outer _)).1
        (subset_convexHull ℝ _ (mem_sdiff.mp h.center_core).1) (fun inside => xU (h.island.2 x xv inside))
        ((orientation_cyclic d (B i) (B (successor i))).symm ▸ h.outer_pos i h.center_core) ray
      have wU := (mem_sdiff.mp (mem_filter.mp spec.1).1).1
      have nz (p t : Pt) (pm : p∈U) (tm : t∈U) (pt : p≠t) :=
        orientation_nonzero h.gp (h.island.1 pm) (h.island.1 tm) xv pt
          (fun e => xU (e ▸ pm)) (fun e => xU (e ▸ tm))
      have nw (k) : w≠B k := fun e => (mem_sdiff.mp (mem_filter.mp spec.1).1).2 (e ▸ h.outer k)
      have sector := occupied_sector ray side spec.2.1
        (nz _ _ (mem_filter.mp (h.outer _)).1 wU (nw _).symm) (nz _ _ wU (mem_filter.mp (h.outer _)).1 (nw _))
      exact ⟨i,mem_univ _,by simpa [outerSector,eq] using And.intro xa sector⟩
    | none =>
      obtain ⟨t,step⟩ := successor_surjective i
      have left := h.adjacent_apexes noHex t
      have right := h.adjacent_apexes noHex i
      rw [step,eq] at left
      rw [eq] at right
      obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (left.resolve_right (by decide))
      obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp (right.resolve_left (by decide))
      have both := gap_covered h noHex t hl (step ▸ eq) (step ▸ hr) xv xU (step ▸ ray)
      rw [step] at both
      rcases both with a|b
      · exact ⟨t,mem_univ _,by simpa [outerSector,hl,step] using And.intro xa a⟩
      · exact ⟨successor i,mem_univ _,by simpa [outerSector,hr] using And.intro xa b⟩

end
end ConvexHoles.Hexagon
