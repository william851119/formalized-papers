import ConvexHoles.SignatureRelabel
import ConvexHoles.SignatureConvexity

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

def SortedPacketConstraints {n : ℕ} (σ : Fin n→Fin n→Fin n→Bool) : Prop :=
  ∀ i j k l : Fin n,i<j → j<k → k<l → PacketAllowed (σ i j k) (σ i j l) (σ i k l) (σ j k l)

def LeftTriangleWitness {l r : ℕ} (σ : Fin (l+r)→Fin (l+r)→Fin (l+r)→Bool) : Prop :=
  ∃ p a b c : Fin (l+r),p.val<l ∧ a.val<l ∧ b.val<l ∧ c.val<l ∧ InTriangleCertificate σ p a b c

def CrossesColorCut {l r : ℕ} (w : Fin 5 ↪ Fin (l+r)) : Prop :=
  (∃ i,(w i).val<l) ∧ ∃ j,l ≤ (w j).val

/-- The finite sign problem sufficient for ABH Lemma 14. Only increasing
triples are queried from the table; arbitrary triples use permutation parity.
This formulation can be discharged by a checked finite certificate. -/
def FiniteDividedFromLeft (l r : ℕ) : Prop :=
  ∀ σ : Fin (l+r)→Fin (l+r)→Fin (l+r)→Bool,SortedPacketConstraints σ →
    LeftTriangleWitness (l:=l) (r:=r) (extendSigns σ) →
    ∃ w : Fin 5 ↪ Fin (l+r),CrossesColorCut (l:=l) (r:=r) w ∧ FiveCycleCertificate (extendSigns σ) w

/-- Soundness of the sign problem for geometric divided 5-holes with a
nonconvex left color. No statement about unreached sign patterns is used. -/
theorem geometric_divided_from_finite (A B : Finset (Space 2)) (gp : GeneralPosition (A∪B))
    (large : 4≤A.card) (hb : B.Nonempty) (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,L a<L b) (nonconvex : ¬ConvexPosition A)
    (finite : FiniteDividedFromLeft A.card B.card) : (dividedHoles A B).Nonempty := by
  obtain ⟨E,e,mon,left,right⟩ := sorted_divided_realization A B (card_pos.mp (by omega)) hb L sep
  let P (i : Fin (A.card+B.card)) := E (e i).val
  let σ i j k := tripleSign (P i) (P j) (P k)
  have pack : SortedPacketConstraints σ := fun i j k l ij jk kl => signature_packet (mon ij) (mon jk) (mon kl)
  let V := (A∪B).image E
  let p : Fin (A.card+B.card) ↪ ↥V := {
    toFun i := ⟨P i,mem_image_of_mem E (e i).property⟩
    inj' := fun a b eq => e.injective (Subtype.ext (E.injective (congrArg Subtype.val eq))) }
  have eq : extendSigns σ=σ := by
    funext a b c
    exact extendSigns_sound V (generalPosition_linear_image E _ gp) p a b c
  have gpa := generalPosition_linear_image E A (generalPosition_subset gp Finset.subset_union_left)
  have ca : 4≤(A.image E).card := by rwa [card_image_of_injective _ E.injective]
  obtain ⟨u,ua,a,av,b,bv,c,cv,_,_,_,tri⟩ := (nonconvex_triangle_iff gpa ca).mp
    (nonconvex ∘ (convexPosition_linear_image_iff E A).mp)
  have label (z : Space 2) (hv : z∈A.image E) : ∃ i : Fin (A.card+B.card), i.val<A.card ∧ P i=z := by
    obtain ⟨x,xv,rfl⟩ := mem_image.mp hv
    let z : ↥(A∪B) := ⟨x,Finset.mem_union_left B xv⟩
    have id : (e (e.symm z)).val=x := congrArg Subtype.val (e.apply_symm_apply z)
    exact ⟨e.symm z,(left _).mp (id ▸ xv),congrArg E id⟩
  obtain ⟨i,ia,ei⟩ := label u ua
  obtain ⟨j,ja,ej⟩ := label a (mem_erase.mp av).2
  obtain ⟨k,ka,ek⟩ := label b (mem_erase.mp bv).2
  obtain ⟨l,la,el⟩ := label c (mem_erase.mp cv).2
  have inside : LeftTriangleWitness (l:=A.card) (r:=B.card) (extendSigns σ) := by
    rw [eq]
    refine ⟨i,j,k,l,ia,ja,ka,la,?_⟩
    simpa only [InTriangleCertificate,σ,ei,ej,ek,el] using tri
  obtain ⟨w,⟨⟨i,hi⟩,⟨j,hj⟩⟩,ok⟩ := finite σ pack inside
  rw [eq] at ok
  exact labeled_divided_cycle A B gp E e w ok ⟨i,(left _).mpr hi⟩ ⟨j,(right _).mpr hj⟩

/-- ABH Lemma 14 as an implication from one precisely bounded finite
order-type search on five left and six right labels. -/
theorem abh_fourteen_of_certificate (finite : FiniteDividedFromLeft 5 6)
    (A B : Finset (Space 2)) (gp : GeneralPosition (A∪B)) (ca : A.card=5) (cb : B.card=6)
    (L : Space 2 →ₗ[ℝ] ℝ) (sep : ∀a∈A,∀b∈B,L a<L b) (nonconvex : ¬ConvexPosition A) :
    (dividedHoles A B).Nonempty := geometric_divided_from_finite A B gp (by omega)
      (card_pos.mp (by omega)) L sep nonconvex (by simpa [ca,cb] using finite)

end
end ConvexHoles
