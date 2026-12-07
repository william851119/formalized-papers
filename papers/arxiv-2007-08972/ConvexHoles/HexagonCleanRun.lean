import ConvexHoles.HexagonSectorBoundary
import ConvexHoles.HexagonMatching

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical Fin.NatCast
noncomputable section

theorem LayeredFan.sector_angular {b c : ℕ} [NeZero b] [NeZero c] {V A U : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
    {x : Pt} (xa : x∈A) (xv : x∈V) (xu : x∉U) (i : Fin b) {w : Pt}
    (chosen : fanApex V U B d i=some w) :
    x∈outerSector V A U B d i ↔ InCone w (B i) (B (successor i)) x := by
  have spec := fanApex_spec chosen
  have inc := (mem_filter.mp spec.1).1
  have outer : 0<planarOrientation w (B i) (B (successor i)) := (orientation_cyclic w (B i) (B (successor i))).symm ▸ h.outer_pos i inc
  have tri : ({w,B i,B (successor i)}:Set Pt)⊆(U:Set Pt) := by
    rintro z (rfl|rfl|eq)
    · exact (mem_sdiff.mp inc).1
    · exact (mem_filter.mp (h.outer i)).1
    · exact (Set.mem_singleton_iff.mp eq) ▸ (mem_filter.mp (h.outer _)).1
  simp [outerSector,chosen,xa,sector_iff_cone outer (fun inside => xu (h.island.2 x xv (convexHull_mono tri inside)))]

/-- The unmatched vertex belongs to at most two of the three-sectors:
each sector containing it must also contain one of its two hull neighbors,
and each of those neighbors is private to a single sector. -/
theorem LayeredFan.unmatched_at_most_two {b c : ℕ} [NeZero b] [NeZero c] {V A U : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
    (av : A⊆V) (dis : Disjoint A U) (inside : (U:Set Pt)⊆convexHull ℝ (A:Set Pt))
    (conv : ConvexPosition A) (size : 3≤A.card)
    (allOcc : ∀i,(fanApex V U B d i).isSome=true) (f : Fin b ↪ Pt)
    (own : ∀i,f i∈outerSector V A U B d i) (private_ : ∀i j,i≠j → f i∉outerSector V A U B d j)
    {z : Pt} (za : z∈A) (res : A \ univ.image f={z}) :
    (univ.filter (fun i => z∈outerSector V A U B d i)).card≤2 := by
  let T := univ.filter (fun i => z∈outerSector V A U B d i)
  have disj {x} (xa : x∈A) := Finset.disjoint_left.mp dis xa
  have remain : z∈A \ univ.image f := res ▸ mem_singleton_self z
  have left (i) : f i≠z := fun eq => (mem_sdiff.mp remain).2 (eq ▸ mem_image_of_mem f (mem_univ i))
  have fA (i) : f i∈A := by
    have hs := own i
    simpa [outerSector,apexAt_some (allOcc i)] using (mem_filter.mp (show f i∈A.filter
      (·∈threeSector (B (successor i)) (apexAt V U B d i) (B i)) from by simpa [outerSector,apexAt_some (allOcc i)] using hs)).1
  have positive : 0<A.card := by omega
  letI : NeZero A.card := ⟨positive.ne'⟩
  obtain ⟨P,image,turns⟩ := cyclic_enumeration h.gp av conv (card_pos.mp positive)
  obtain ⟨k,_,eq⟩ := mem_image.mp ((Finset.ext_iff.mp image z).mpr za)
  obtain ⟨j,step⟩ := successor_surjective k
  have inA (t) : P t∈A := (Finset.ext_iff.mp image (P t)).mp (mem_image_of_mem P (mem_univ t))
  have identify (t : Fin A.card) (diff : P t≠z) (i : Fin b) (ms : P t∈outerSector V A U B d i) : f i=P t := by
    have inF : P t∈univ.image f := by
      by_contra bad
      exact diff (mem_singleton.mp (res ▸ mem_sdiff.mpr ⟨inA t,bad⟩))
    obtain ⟨l,_,e⟩ := mem_image.mp inF
    have equal : l=i := by
      by_contra ne
      exact private_ l i ne (e ▸ ms)
    exact equal ▸ e
  have sub : T.image f⊆({P j,P (successor k)}:Finset Pt) := by
    intro x hit
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
    have w := apexAt_some (allOcc i)
    have data := fanApex_spec w
    have wU := (mem_sdiff.mp (mem_filter.mp data.1).1).1
    have angular (y) (ya : y∈A) := h.sector_angular ya (av ya) (disj ya) i w
    have near := sector_boundary_neighbor size image turns h.gp av conv (inside wU) (h.island.1 wU)
      (fun wa => disj wa wU) (fA i) step (fun e => left i (e.trans eq))
      (eq ▸ (angular z za).mp (mem_filter.mp hi).2) ((angular _ (fA i)).mp (own i))
    rcases near with before|after
    · apply mem_insert.mpr; left
      apply identify _ _ _ ((angular _ (inA j)).mpr before)
      exact fun e => (successor_ne (by omega : 2≤A.card) j) (step.trans (P.injective (eq.trans e.symm)))
    · apply mem_insert.mpr; right; apply mem_singleton.mpr
      apply identify _ _ _ ((angular _ (inA _)).mpr after)
      exact fun e => successor_ne (by omega : 2≤A.card) k (P.injective (e.trans eq.symm))
  have count := card_le_card sub
  rw [card_image_of_injective _ f.injective] at count
  exact count.trans (by simpa using (card_insert_le (P j) ({P (successor k)}:Finset Pt)))

/-- Three disjoint blocks of length five suffice to avoid two bad indices. -/
theorem five_away {b : ℕ} [NeZero b] (large : 15≤b) (T : Finset (Fin b)) (small : T.card≤2) :
    ∃i : Fin b,∀k : ℕ,k<5 → i+(k:Fin b)∉T := by
  by_contra! hit
  let start (j : Fin 3) : Fin b := ⟨5*j.val,by have := j.isLt; omega⟩
  have every (j : Fin 3) := hit (start j)
  choose k hk mem using every
  let f (j : Fin 3) : Fin b := start j+(k j:Fin b)
  have val (j : Fin 3) : (f j).val=5*j.val+k j := by
    have h₁ := j.isLt
    have h₂ := hk j
    change ((5*j.val+((k j)%b))%b)=_
    rw [Nat.mod_eq_of_lt (by omega : k j<b),Nat.mod_eq_of_lt (by omega)]
  have inj : Function.Injective f := by
    intro i j eq
    have same := congrArg Fin.val eq
    rw [val,val] at same
    have := hk i
    have := hk j
    apply Fin.ext
    omega
  have sub : univ.image f⊆T := by rintro x hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact mem j
  have count := card_le_card sub
  simp [card_image_of_injective _ inj] at count
  omega

end
end ConvexHoles.Hexagon
