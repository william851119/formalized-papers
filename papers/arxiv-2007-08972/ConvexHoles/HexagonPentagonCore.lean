import ConvexHoles.HexagonRecenter

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical Fin.NatCast
noncomputable section

private theorem cyclic_values {n : ℕ} [NeZero n] (i : Fin n) {k : ℕ} (hk : k<n) :
    (i+(k:Fin n)).val=if i.val+k<n then i.val+k else i.val+k-n := by
  change (i.val+(k%n))%n=_
  rw [Nat.mod_eq_of_lt hk]
  split
  · rename_i small; exact Nat.mod_eq_of_lt small
  · rename_i big
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem consecutive_turns {n m : ℕ} [NeZero n] (room : m≤n) {p : Fin n → Pt}
    (turns : PositiveTurns p) (s : Fin n) : PositiveTurns (fun t : Fin m => p (s+(t.val:Fin n))) := by
  intro i j k ij jk
  have iv := cyclic_values s (i.isLt.trans_le room)
  have jv := cyclic_values s (j.isLt.trans_le room)
  have kv := cyclic_values s (k.isLt.trans_le room)
  let a := s+(i.val:Fin n)
  let b := s+(j.val:Fin n)
  let c := s+(k.val:Fin n)
  have one : a<b ∧ b<c ∨ b<c ∧ c<a ∨ c<a ∧ a<b := by
    change _ ∧ _ ∨ _ ∧ _ ∨ _ ∧ _
    have hj : i.val<j.val := ij
    have hk : j.val<k.val := jk
    change a.val<b.val ∧ b.val<c.val ∨ b.val<c.val ∧ c.val<a.val ∨ c.val<a.val ∧ a.val<b.val
    dsimp [a,b,c]
    rw [iv,jv,kv]
    split_ifs <;> omega
  rcases one with ord|ord|ord
  · exact turns a b c ord.1 ord.2
  · exact (orientation_cyclic (p a) (p b) (p c)).symm ▸ turns b c a ord.1 ord.2
  · exact (orientation_cyclic (p c) (p a) (p b)) ▸ turns c a b ord.1 ord.2

theorem LayeredFan.apex_run {b c : ℕ} [NeZero b] [NeZero c] {V U : Finset Pt} {B : Fin b ↪ Pt}
    {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
    (occ : ∀i,(fanApex V U B d i).isSome=true) (small : (layer (core U)).card≤b) (i : Fin b) :
    ∃q : Fin c, ∀k : ℕ,C (q+(k:Fin c))=apexAt V U B d (i+(k:Fin b)) := by
  obtain ⟨q,first,_⟩ := h.edge_matching occ small i
  refine ⟨q,?_⟩
  intro k
  induction k with
  | zero => simpa using first
  | succ k ih =>
    obtain ⟨j,left,right⟩ := h.edge_matching occ small (i+(k:Fin b))
    have same := C.injective (left.trans ih.symm)
    rw [same,successor_add h.cs,successor_add (le_trans (by decide : 2≤3) h.bs)] at right
    simpa [Nat.cast_add,add_assoc] using right

private theorem closing_edge {p : Fin 5 → Pt} (turns : PositiveTurns p) {d : Pt}
    (left : ∀i : Fin 4,0<planarOrientation (p i.castSucc) (p i.succ) d)
    (outside : d∉convexHull ℝ (Set.range p)) : 0<planarOrientation (p 0) (p 4) d := by
  by_contra! weak
  have flip (a b : Pt) : planarOrientation a b d= -planarOrientation b a d := by unfold planarOrientation; ring
  have intr (a b c : Fin 5) (ab : a<b) (bc : b<c)
      (l : 0≤planarOrientation (p a) (p b) d) (m : 0≤planarOrientation (p b) (p c) d)
      (r : 0≤planarOrientation (p c) (p a) d) : False := by
    apply outside (convexHull_mono _ ((mem_triangle_iff_sides (turns a b c ab bc)).mpr ⟨l,m,r⟩))
    rintro x (rfl|rfl|eq)
    · exact Set.mem_range_self a
    · exact Set.mem_range_self b
    · exact (Set.mem_singleton_iff.mp eq) ▸ Set.mem_range_self c
  by_cases first : 0≤planarOrientation (p 2) (p 0) d
  · exact intr 0 1 2 (by decide) (by decide) (left 0).le (left 1).le first
  by_cases second : 0≤planarOrientation (p 3) (p 0) d
  · exact intr 0 2 3 (by decide) (by decide) (by rw [flip]; linarith) (left 2).le second
  exact intr 0 3 4 (by decide) (by decide) (by rw [flip]; linarith) (left 3).le (by rw [flip]; linarith)

/-- Any five consecutive third-layer vertices must contain a fourth-layer
point. An empty pentagon separated from the current center would extend
to a six-hole across its closing edge. -/
theorem pentagon_core_point {V U : Finset Pt} (gp : GeneralPosition V) (island : IsIsland V U)
    (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H) {d : Pt} (dc : d∈core (core U))
    (p : Fin 5 ↪ Pt) (pm : ∀i,p i∈layer (core U)) (turns : PositiveTurns p)
    (left : ∀i : Fin 4,0<planarOrientation (p i.castSucc) (p i.succ) d) :
    ∃x∈core (core U), x∈convexHull ℝ (Set.range p) := by
  by_cases dh : d∈convexHull ℝ (Set.range p)
  · exact ⟨d,dc,dh⟩
  by_contra! empty
  let Q := univ.image p
  have rng : (Q:Set Pt)=Set.range p := by ext x; simp [Q]
  have sub : Q⊆layer (core U) := by
    intro z hz; obtain ⟨i,_,rfl⟩ := mem_image.mp hz; exact pm i
  have cv := convex_of_positive_turns (by decide : 2≤5) p p.injective turns
  have subC : Q⊆core U := sub.trans (filter_subset ..)
  have next := core_island island
  have hull := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr subC)
  have hole : IsHole V Q := by
    refine ⟨subC.trans next.1,cv,Set.disjoint_left.mpr ?_⟩
    intro x xv inside
    have xin := interior_subset inside
    have xu := next.2 x xv (hull xin)
    have xl : x∉layer (core U) := fun h => extreme_outside_interior (mem_filter.mp h).2 (interior_mono hull inside)
    exact empty x (mem_sdiff.mpr ⟨xu,xl⟩) (rng ▸ xin)
  have close := closing_edge turns left dh
  obtain ⟨H,size,hh⟩ := six_hole_of_pentagon_sector gp p turns hole (next.1 (mem_sdiff.mp dc).1)
    ⟨left 0,close,left 3⟩
  exact noHex H size hh

end
end ConvexHoles.Hexagon
