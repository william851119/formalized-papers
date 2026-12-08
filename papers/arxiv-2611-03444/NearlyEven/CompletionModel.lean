import NearlyEven.LabelParity

namespace NearlyEven.Completion
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- A contains the possible leftovers. Inside B the center is joined to every
matched helper. Any extra vertex in B is isolated in the surviving graph. -/
structure Gadget (G : SimpleGraph V) (A B : Finset V) (mate : V→V) (z : V) : Prop where
  disjoint : Disjoint A B
  center : z∈B
  matched : ∀x∈A,mate x∈B
  distinct : Set.InjOn mate (A:Set V)
  offCenter : ∀x∈A,mate x≠z
  leaf : ∀x∈A,∀w∈A∪B,G.Adj (mate x) w ↔ w=x ∨ w=z
  isolated : ∀w∈B,w∉A.image mate→w≠z→∀u∈A∪B,¬G.Adj w u

variable {G : SimpleGraph V} {A B : Finset V} {mate : V→V} {z : V}

theorem Gadget.center_out (D : Gadget G A B mate z) : z∉A := fun h=>disjoint_left.mp D.disjoint h D.center
theorem Gadget.mate_out (D : Gadget G A B mate z) {x} (hx : x∈A) : mate x∉A :=
  fun h=>disjoint_left.mp D.disjoint h (D.matched x hx)

/-- The matching partner of a live leftover has label zero. Partners whose
original vertex has already gone have label one if still present. -/
structure Ready (A B : Finset V) (mate : V→V) (z : V) (S : Finset V) (labels : V→Bit) : Prop where
  within : S⊆A∪B
  center : z∈S
  partner : ∀x∈A,x∈S→mate x∈S
  leafLabel : ∀x∈A,mate x∈S→labels (mate x)=if x∈S then 0 else 1
  isolatedLabel : ∀v∈S,v∉A→v∉A.image mate→v≠z→labels v=0

theorem ready_initial (D : Gadget G A B mate z) {R : Finset V} (hR : R⊆A) (labels : V→Bit)
    (leaves : ∀x∈A,labels (mate x)=if x∈R then 0 else 1)
    (isolated : ∀w∈B,w∉A.image mate→w≠z→labels w=0) : Ready A B mate z (R∪B) labels where
  within := union_subset_union hR Subset.rfl
  center := mem_union_right _ D.center
  partner x hx _ := mem_union_right _ (D.matched x hx)
  leafLabel x hx _ := by
    rw [leaves x hx]
    simp [show x∉B from fun hb=>disjoint_left.mp D.disjoint hx hb]
  isolatedLabel w hw wa wy wz := isolated w ((mem_union.mp hw).resolve_left (fun h=>wa (hR h))) wy wz

theorem good_independent (G : SimpleGraph V) (S : Finset V) (labels : V→Bit)
    (ind : ∀x∈S,∀y∈S,¬G.Adj x y) (zero : ∀x∈S,labels x=0) : Good G S labels := by
  induction S using Finset.induction_on generalizing labels with
  | empty => exact ⟨_,.refl ..⟩
  | @insert v S absent ih =>
    have good := ih (flip G labels v) (fun x hx y hy=>ind x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      (fun x hx=>by simp [flip,edgeBit,zero x (mem_insert_of_mem hx),ind x (mem_insert_of_mem hx) v (mem_insert_self ..)])
    obtain ⟨out,rest⟩ := good
    exact ⟨out,.step v (mem_insert_self ..) (zero v (mem_insert_self ..)) (by simpa [absent] using rest)⟩

theorem finish_star [Fintype V] (D : Gadget G A B mate z) {S labels} (h : Ready A B mate z S labels)
    (noA : Disjoint S A) (even : stateParity G S labels=0) : Good G S labels := by
  let T := S.erase z
  have outside {w} (hw : w∈T) : w∉A := fun a=>disjoint_left.mp noA (mem_of_mem_erase hw) a
  have inB {w} (hw : w∈T) : w∈B := (mem_union.mp (h.within (mem_of_mem_erase hw))).resolve_left (outside hw)
  have ind : ∀x∈T,∀v∈T,¬G.Adj x v := by
    intro x hx v hv
    by_cases y : x∈A.image mate
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp y
      rw [D.leaf a ha v (h.within (mem_of_mem_erase hv))]
      exact not_or.mpr ⟨fun eq=>outside hv (eq ▸ ha), (mem_erase.mp hv).1⟩
    · exact D.isolated x (inB hx) y (mem_erase.mp hx).1 v (h.within (mem_of_mem_erase hv))
  have zero : ∀v∈T,flip G labels z v=0 := by
    intro v hv
    have live := mem_of_mem_erase hv
    by_cases y : v∈A.image mate
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp y
      have gone : a∉S := fun hs=>disjoint_left.mp noA hs ha
      have adj := (D.leaf a ha z (h.within h.center)).mpr (Or.inr rfl)
      simp [flip,edgeBit,adj,h.leafLabel a ha live,gone,show (1:Bit)+1=0 from rfl]
    · have adj := D.isolated v (inB hv) y (mem_erase.mp hv).1 z (h.within h.center)
      simp [flip,edgeBit,adj,h.isolatedLabel v live (outside hv) y (mem_erase.mp hv).1]
  have good := good_independent G T _ ind zero
  have clean : stateParity G (S.erase z) (flip G labels z)=0 := good.parity
  have legal : labels z=0 := by simpa only [stateParity_delete G labels h.center,clean,add_zero] using even
  obtain ⟨out,rest⟩ := good
  exact ⟨out,.step z h.center legal rest⟩

end
end NearlyEven.Completion
