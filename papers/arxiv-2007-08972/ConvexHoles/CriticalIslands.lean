import ConvexHoles.SignatureFourteen
import ConvexHoles.PentagonPartition

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- P is an island of V when its closed hull contains exactly the points of
P among the original points. -/
def HullIsland (P V : Finset (Space 2)) : Prop :=
  P ⊆ V ∧ ∀ x ∈ V, x ∈ convexHull ℝ (P : Set (Space 2)) → x ∈ P

theorem HullIsland.refl (V : Finset (Space 2)) : HullIsland V V :=
  ⟨Subset.rfl,fun _ hx _ => hx⟩

theorem HullIsland.trans {P Q V : Finset (Space 2)} (h₁ : HullIsland P Q) (h₂ : HullIsland Q V) :
    HullIsland P V := by
  refine ⟨h₁.1.trans h₂.1,fun x hx hp => h₁.2 x (h₂.2 x hx ?_) hp⟩
  exact convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr h₁.1) hp

theorem HullIsland.holes {P V : Finset (Space 2)} (h : HullIsland P V) (n : ℕ) :
    holes P n ⊆ holes V n := by
  intro H member
  obtain ⟨card,incl,cv,empty⟩ := mem_holes.mp member
  refine mem_holes.mpr ⟨card,incl.trans h.1,cv,Set.disjoint_left.mpr ?_⟩
  intro x xv hi
  apply Set.disjoint_left.mp empty (h.2 x xv ?_) hi
  exact convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr incl) (interior_subset hi)

theorem erase_extreme_island {V : Finset (Space 2)} {x : Space 2} (member : x∈V)
    (edge : x∈(convexHull ℝ (V : Set (Space 2))).extremePoints ℝ) : HullIsland (V.erase x) V := by
  refine ⟨erase_subset ..,fun y yv inside => mem_erase.mpr ⟨?_,yv⟩⟩
  rintro rfl
  exact (extreme_iff_not_in_erase member).mp edge inside

/-- The criticality condition used after the two parts have both reached
size six or more. Both colors are separately required to be nonconvex. -/
def CriticalSplit (A B : Finset (Space 2)) : Prop :=
  ∀ x ∈ A ∪ B, x ∈ (convexHull ℝ ((A∪B : Finset _) : Set (Space 2))).extremePoints ℝ →
    ConvexPosition (A.erase x) ∨ ConvexPosition (B.erase x)

theorem peel_to_critical_or_five (A B : Finset (Space 2))
    (ha : 5≤A.card) (hb : 5≤B.card) (na : ¬ConvexPosition A) (nb : ¬ConvexPosition B) :
    ∃ C ⊆ A, ∃ D ⊆ B, HullIsland (C∪D) (A∪B) ∧ 5≤C.card ∧ 5≤D.card ∧
      ¬ConvexPosition C ∧ ¬ConvexPosition D ∧ (C.card=5 ∨ D.card=5 ∨ CriticalSplit C D) := by
  by_cases small : A.card=5 ∨ B.card=5
  · exact ⟨A,Subset.rfl,B,Subset.rfl,.refl _,ha,hb,na,nb,small.elim Or.inl (Or.inr ∘ Or.inl)⟩
  by_cases stop : CriticalSplit A B
  · exact ⟨A,Subset.rfl,B,Subset.rfl,.refl _,ha,hb,na,nb,Or.inr (Or.inr stop)⟩
  unfold CriticalSplit at stop
  push_neg at stop
  obtain ⟨x,mem,edge,left,right⟩ := stop
  have eq : A.erase x ∪ B.erase x = (A∪B).erase x := by ext y; simp; tauto
  have al : 5≤(A.erase x).card := by have := pred_card_le_card_erase (s:=A) (a:=x); omega
  have bl : 5≤(B.erase x).card := by have := pred_card_le_card_erase (s:=B) (a:=x); omega
  obtain ⟨C,ca,D,db,island,cardC,cardD,nc,nd,endpt⟩ :=
    peel_to_critical_or_five (A.erase x) (B.erase x) al bl left right
  rw [eq] at island
  exact ⟨C,ca.trans (erase_subset ..),D,db.trans (erase_subset ..),island.trans (erase_extreme_island mem edge),
    cardC,cardD,nc,nd,endpt⟩
termination_by (A∪B).card
decreasing_by rw [eq]; exact card_erase_lt_of_mem mem

end
end ConvexHoles
