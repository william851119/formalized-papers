import TightJoints.Structural.CompleteFamily
import TightJoints.Structural.Hyperplanes
import TightJoints.Structural.LineSizes

namespace TightJoints.Structural
open KKEntropy.Joints CliquePowers Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

def pointFamily (C : Configuration K P L d) := univ.image (pointPlanes C)

omit [Fintype P] [Fintype L] in
private theorem linePlanes_subset (p : P) (i : Fin d) : linePlanes C p i⊆pointPlanes C p :=
  image_subset_image (erase_subset ..)

/-- After the local compatibility of Lemma 4.2, each codimension-one face is
extended by all the joints on its line. Their number was fixed by Lemma 4.3. -/
theorem enough_cofaces {m : ℕ} (tight : Tight C (m:ℝ)) (hd : 0<d) (shared : ShareAll C)
    (A : Finset (Set (Fin d→K))) (hA : A∈pointFamily C) (H : Set (Fin d→K)) (hH : H∈A) :
    m-d+1≤((pointFamily C).filter (fun B => A.erase H⊆B)).card := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hA
  obtain ⟨i,_,rfl⟩ := mem_image.mp hH
  rw [erase_plane]
  let l := C.pick p i
  have inc : (C.linePoints l).image (pointPlanes C) ⊆
      (pointFamily C).filter (fun B => linePlanes C p i⊆B) := by
    intro B hB
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hB
    obtain ⟨j,hj⟩ := (C.mem_star ..).mp ((C.mem_linePoints ..).mp hq)
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),shared p q i j hj.symm ▸ linePlanes_subset q j⟩
  have size := tight.line_size hd l
  have dim : d≤m := Nat.cast_le.mp tight.range
  have eq : (C.linePoints l).card=m-d+1 := by
    apply (Nat.cast_inj (R:=ℝ)).mp
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sub dim] using size
  have le := card_le_card inc
  rwa [card_image_of_injective _ (pointPlanes_injective C),eq] at le

/-- The affine hyperplanes in an extremal configuration form a family in
general position. Its d-wise intersections are the joints and its
(d−1)-wise intersections are the lines. Each member of H is a coordinate
hyperplane in some joint's invertible affine chart. -/
structure Arrangement (C : Configuration K P L d) (H : Finset (Set (Fin d→K))) : Prop where
  hyperplanes : ∀ h∈H,∃p i,h=planeAt C p i
  points : ∀ Z : Set (Fin d→K),(∃p,Z={C.point p}) ↔
    ∃A∈H.powersetCard d,Z=⋂₀ (A : Set (Set (Fin d→K)))
  lines : ∀ Z : Set (Fin d→K),(∃l,Z=lineSet C l) ↔
    ∃A∈H.powersetCard (d-1),Z=⋂₀ (A : Set (Set (Fin d→K)))
  general_position : ∀A∈H.powersetCard (d+1),⋂₀ (A : Set (Set (Fin d→K)))=∅

/-- Theorem 1.3 after Lemma 4.2, following the paper's passage through the
equality case for a uniform family. -/
theorem classification_of_shared {M : ℝ} (tight : Tight C M) (hd : 0<d) (shared : ShareAll C) :
    ∃ (m : ℕ) (H : Finset (Set (Fin d→K))),M=m ∧ H.card=m ∧ Arrangement C H := by
  obtain ⟨⟨m,_,rfl⟩,_,_⟩ := lemma4_3 tight hd
  have dim : d≤m := Nat.cast_le.mp tight.range
  have c : (pointFamily C).card=m.choose d := by
    rw [pointFamily,card_image_of_injective _ (pointPlanes_injective C),card_univ]
    exact_mod_cast (show (Fintype.card P:ℝ)=(m.choose d:ℝ) by simpa using tight.points)
  have uniform A (h : A∈pointFamily C) : A.card=d := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact pointPlanes_card C p
  obtain ⟨H,card,complete⟩ := complete_of_uniform_cofaces hd dim uniform c (enough_cofaces tight hd shared)
  have locate (A : Finset (Set (Fin d→K))) : A∈H.powersetCard d ↔ ∃p,pointPlanes C p=A := by
    rw [←complete]
    simp [pointFamily]
  have inherited (p : P) : pointPlanes C p⊆H :=
    (mem_powersetCard.mp ((locate _).mpr ⟨p,rfl⟩)).1
  refine ⟨m,H,rfl,card,?_⟩
  constructor
  · intro h hh
    obtain ⟨A,sub,aH,sz⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hh)
      (by rw [card_singleton]; omega) (card ▸ dim)
    obtain ⟨p,rfl⟩ := (locate A).mp (mem_powersetCard.mpr ⟨aH,sz⟩)
    obtain ⟨i,_,hi⟩ := mem_image.mp (sub (mem_singleton_self h))
    exact ⟨p,i,hi.symm⟩
  · intro Z
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨pointPlanes C p,(locate _).mpr ⟨p,rfl⟩,(vertex_intersection C p).symm⟩
    · rintro ⟨A,hA,rfl⟩
      obtain ⟨p,rfl⟩ := (locate A).mp hA
      exact ⟨p,vertex_intersection C p⟩
  · intro Z
    constructor
    · rintro ⟨l,rfl⟩
      obtain ⟨p,_,hp⟩ := (C.mem_linesOn ..).mp (tight.used hd ▸ mem_univ l)
      obtain ⟨i,rfl⟩ := (C.mem_star ..).mp hp
      exact ⟨linePlanes C p i,mem_powersetCard.mpr
        ⟨(linePlanes_subset p i).trans (inherited p),linePlanes_card C p i⟩,(line_intersection C p i).symm⟩
    · rintro ⟨A,hA,rfl⟩
      obtain ⟨aH,sz⟩ := mem_powersetCard.mp hA
      obtain ⟨B,sub,bH,bsize⟩ := exists_subsuperset_card_eq aH (sz ▸ Nat.sub_le ..) (card ▸ dim)
      obtain ⟨p,rfl⟩ := (locate B).mp (mem_powersetCard.mpr ⟨bH,bsize⟩)
      obtain ⟨h,ha,eq⟩ := exists_eq_insert_iff.mpr ⟨sub,by rw [bsize,sz]; omega⟩
      have hh : h∈pointPlanes C p := eq ▸ mem_insert_self h A
      obtain ⟨i,_,rfl⟩ := mem_image.mp hh
      have e := erase_plane C p i
      rw [←eq,erase_insert ha] at e
      exact ⟨C.pick p i,e ▸ line_intersection C p i⟩
  · intro A hA
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hA
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have eq (h : Set (Fin d→K)) (hh : h∈A) : ∃p,pointPlanes C p=A.erase h ∧ C.point p=x := by
      obtain ⟨p,hp⟩ := (locate _).mp (mem_powersetCard.mpr
        ⟨(erase_subset ..).trans sub,by rw [card_erase_of_mem hh,sz]; omega⟩)
      refine ⟨p,hp,?_⟩
      have inx : x∈⋂₀ (pointPlanes C p : Set (Set (Fin d→K))) := by
        intro V hv
        exact hx V (erase_subset _ _ (hp ▸ hv))
      rw [vertex_intersection] at inx
      exact (Set.mem_singleton_iff.mp inx).symm
    obtain ⟨h,hh,j,hj,hj'⟩ := one_lt_card.mp (show 1<A.card by omega)
    obtain ⟨p,hp,xp⟩ := eq h hh
    obtain ⟨q,hq,xq⟩ := eq j hj
    obtain rfl : p=q := C.distinct (xp.trans xq.symm)
    have have_j := mem_erase.mpr ⟨Ne.symm hj',hj⟩
    rw [←hp,hq] at have_j
    exact (mem_erase.mp have_j).1 rfl

end
end TightJoints.Structural
