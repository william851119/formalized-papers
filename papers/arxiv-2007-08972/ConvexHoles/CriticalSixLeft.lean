import ConvexHoles.CriticalWedgeIndex
import ConvexHoles.CriticalWedgeTotals
import ConvexHoles.OuterWedgeEnds
import ConvexHoles.WedgeOccupantSectors
import ConvexHoles.WedgeTruncation

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- With exactly six left points, no indexed wedge of the five leftmost
right points can hold three of them. The separating cut retains every
left point, so a divided pentagon in the prefix remains a divided pentagon. -/
private theorem prefix_wedge_cap (sixFive : FiniteWedgeBound 6 5 false false)
    {A D : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪D))
    (left : A.card=6) (right : D.card=5) (ca : c∈A)
    (sep : ∀a∈A,∀b∈D,a 0<b 0)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (clear : ∀x∈A,x≠c → x 0≠c 0) (none : ¬(dividedHoles A D).Nonempty) (i : ℕ) :
    (wedgeOccupants A D c i).card≤2 := by
  rcases (wedgeOccupants A D c i).eq_empty_or_nonempty with empty|occ
  · simp [empty]
  obtain ⟨p,hp⟩ := occ
  have valid : i≤(forwardRays A c).card := by
    have rank : wedgeIndex A c p=i := (mem_filter.mp hp).2
    rw [←rank]
    exact card_filter_le ..
  obtain ⟨u,ua,v,va,pos,adj,eq⟩ := occupant_sector_eq gp ca sep inner clear valid ⟨p,hp⟩
  have cu : c≠u := fun e=>by simp [e,planarOrientation] at pos
  have cv : c≠v := fun e=>by simp [e] at pos
  have uv : u≠v := fun e=>by simp [e] at pos
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  rw [eq]
  exact abh_sixteen_of_certificate sixFive A D gp left right L sep none c ca u ua v va cu cv uv adj (by simp)

/-- Proposition 21 with six left points. Its local triple condition places
all right points outside a triple in at most one other wedge. The five
leftmost points cannot occupy just two wedges of size at most two. -/
theorem critical_six_left (sixFive : FiniteWedgeBound 6 5 false false)
    {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (inj : Set.InjOn (fun x : Space 2=>x 0) ((A∪B : Finset _):Set _))
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (crit : CriticalSplit A B) (nb : ¬ConvexPosition B) (two : (outerIn A B).card=2)
    (left : A.card=6) (none : ¬(dividedHoles A B).Nonempty)
    (eighteen : ThreeWedgeCap A B c)
    (pairs : NoDoubleRun (fun k=>(wedgeOccupants A B c k).card) ((forwardRays A c).card+1))
    (concentrated : ∀ i, i≤(forwardRays A c).card → (wedgeOccupants A B c i).card=3 →
      ∃ j, ∀ k, k≠i → (wedgeOccupants A B c k).Nonempty → k=j) :
    B.card<A.card := by
  by_contra! many
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  have leftInj := inj.mono (coe_subset.mpr (Finset.subset_union_left (s₁:=A) (s₂:=B)))
  have rightInj := inj.mono (coe_subset.mpr (Finset.subset_union_right (s₁:=A) (s₂:=B)))
  have clear (x) (xa : x∈A) (ne : x≠c) : x 0≠c 0 := fun h=>ne (leftInj xa ca h)
  obtain ⟨h,countPrefix,subHoles⟩ := initial_right_cut A B L sep rightInj 5 (by decide) (by omega)
  let D := B.filter (fun b=> L b≤h)
  have five : D.card=5 := countPrefix
  have db : D⊆B := filter_subset ..
  have bound := prefix_wedge_cap sixFive
    (generalPosition_subset gp (Finset.union_subset_union (Finset.Subset.refl A) db)) left five ca
    (fun a aa b bd=>sep a aa b (db bd)) inner clear (fun ex=>none (ex.mono subHoles))
  let w := fun i=>(wedgeOccupants A B c i).card
  let n := (forwardRays A c).card+1
  have noThree (i) (inside : i<n) : w i≠3 := by
    intro triple
    obtain ⟨j,only⟩ := concentrated i (Nat.le_of_lt_succ inside) triple
    have cover : D⊆wedgeOccupants A D c i ∪ wedgeOccupants A D c j := by
      intro p pd
      let k := wedgeIndex A c p
      by_cases eq : k=i
      · exact mem_union_left _ (mem_filter.mpr ⟨pd,eq⟩)
      · have occ : (wedgeOccupants A B c k).Nonempty := ⟨p,mem_filter.mpr ⟨db pd,rfl⟩⟩
        exact mem_union_right _ (mem_filter.mpr ⟨pd,only k eq occ⟩)
    have count := (card_le_card cover).trans (card_union_le ..)
    have bi := bound i
    have bj := bound j
    omega
  have cap (i) (inside : i<n) : w i≤3 :=
    critical_wedge_occupants gp left.ge sep nb crit ca inner clear (Nat.le_of_lt_succ inside)
      (Or.inr two.ge) eighteen
  have iso : TripleIsolation w n := fun i _ hi _ three=>False.elim (noThree i hi three)
  obtain ⟨active,ends⟩ := two_outer_end gp ca inner sep leftInj two
  have below := proposition_twenty_one_sum w A.card n (by omega) active cap pairs iso (by simpa [n,w] using ends)
  change (∑ i∈range ((forwardRays A c).card+1),(wedgeOccupants A B c i).card)<A.card at below
  rw [sum_wedge_occupants] at below
  exact below.not_ge many

end
end ConvexHoles
