import TightJoints.Structural.Main

namespace TightJoints.SetTheory
open KKEntropy.Joints CliquePowers TightJoints.Structural Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

/-- Abstract containment coordinates for the joints and lines of an equality
configuration, with the full set of marked incidences retained. -/
structure IncidenceModel (C : Configuration K P L d) (U : Finset (Set (Fin d→K))) where
  joint : P ≃ U.powersetCard d
  line : L ≃ U.powersetCard (d-1)
  incident : ∀ p l,l∈C.star p ↔ (line l).val⊆(joint p).val

omit [Fintype P] [Fintype L] in
private theorem facet_of_point (p : P) (B : Finset (Set (Fin d→K))) (hd : 0<d)
    (sub : B⊆pointPlanes C p) (size : B.card=d-1) :
    ∃i : Fin d,linePlanes C p i=B := by
  obtain ⟨h,hB,eq⟩ := exists_eq_insert_iff.mpr ⟨sub,by rw [pointPlanes_card,size]; omega⟩
  have mem : h∈pointPlanes C p := eq ▸ mem_insert_self h B
  obtain ⟨i,_,rfl⟩ := mem_image.mp mem
  exact ⟨i,by rw [←erase_plane,←eq,erase_insert hB]⟩

/-- The incidence form of the structural theorem needed in the equality
proof of Theorem 1.7. It records which original line corresponds to each
facet of a joint's d-set. -/
theorem incidence_model {x : ℝ} (tight : Tight C x) (hd : 0<d) :
    ∃ (U : Finset (Set (Fin d→K))), (U.card:ℝ)=x ∧ Nonempty (IncidenceModel C U) := by
  have shared := lemma4_2 tight hd
  obtain ⟨⟨m,_,rfl⟩,_,_⟩ := lemma4_3 tight hd
  have dim : d≤m := Nat.cast_le.mp tight.range
  have c : (pointFamily C).card=m.choose d := by
    rw [pointFamily,card_image_of_injective _ (pointPlanes_injective C),card_univ]
    exact_mod_cast (show (Fintype.card P:ℝ)=(m.choose d:ℝ) by simpa using tight.points)
  have uni A (h : A∈pointFamily C) : A.card=d := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact pointPlanes_card C p
  obtain ⟨U,size,full⟩ := complete_of_uniform_cofaces hd dim uni c (enough_cofaces tight hd shared)
  have hit (p : P) : pointPlanes C p∈U.powersetCard d := full ▸ mem_image_of_mem _ (mem_univ p)
  let joint : P ≃ U.powersetCard d := Equiv.ofBijective (fun p => ⟨pointPlanes C p,hit p⟩)
    ⟨fun _ _ h => pointPlanes_injective C (congrArg Subtype.val h),by
      intro A
      have aF : A.val∈pointFamily C := by rw [full]; exact A.property
      obtain ⟨p,_,hp⟩ := mem_image.mp (show A.val∈pointFamily C from aF)
      exact ⟨p,Subtype.ext hp⟩⟩
  have used (l : L) : ∃p i,C.pick p i=l := by
    obtain ⟨p,_,hp⟩ := (C.mem_linesOn ..).mp (tight.used hd ▸ mem_univ l)
    exact ⟨p,(C.mem_star ..).mp hp⟩
  choose p₀ i₀ agree using used
  let code (l : L) := linePlanes C (p₀ l) (i₀ l)
  have face (p : P) (i : Fin d) : code (C.pick p i)=linePlanes C p i :=
    shared _ _ _ _ (agree _)
  have valid (l : L) : code l∈U.powersetCard (d-1) := mem_powersetCard.mpr
    ⟨(image_subset_image (erase_subset ..)).trans (mem_powersetCard.mp (hit (p₀ l))).1,
      linePlanes_card ..⟩
  let line (l : L) : U.powersetCard (d-1) := ⟨code l,valid l⟩
  have sur : Function.Surjective line := by
    intro B
    obtain ⟨sub,bc⟩ := mem_powersetCard.mp B.property
    obtain ⟨A,bA,aU,ac⟩ := exists_subsuperset_card_eq sub (show B.val.card≤d by omega) (size ▸ dim)
    obtain ⟨p,hp⟩ := joint.surjective ⟨A,mem_powersetCard.mpr ⟨aU,ac⟩⟩
    have eq : pointPlanes C p=A := congrArg Subtype.val hp
    obtain ⟨i,hi⟩ := facet_of_point p B.val hd (eq ▸ bA) bc
    exact ⟨C.pick p i,Subtype.ext ((face p i).trans hi)⟩
  have card : Fintype.card L=Fintype.card ↥(U.powersetCard (d-1)) := by
    rw [Fintype.card_coe,card_powersetCard,size]
    exact_mod_cast (show (Fintype.card L:ℝ)=(m.choose (d-1):ℝ) by simpa using tight.lines)
  have bij := (Fintype.bijective_iff_surjective_and_card line).mpr ⟨sur,card⟩
  refine ⟨U,by rw [size],⟨⟨joint,Equiv.ofBijective line bij,fun p l => ?_⟩⟩⟩
  change l∈C.star p ↔ code l⊆pointPlanes C p
  constructor
  · intro mem
    obtain ⟨i,rfl⟩ := (C.mem_star ..).mp mem
    rw [face]
    exact image_subset_image (erase_subset ..)
  · intro sub
    obtain ⟨i,hi⟩ := facet_of_point p _ hd sub (mem_powersetCard.mp (valid l)).2
    exact (C.mem_star ..).mpr ⟨i,bij.injective (Subtype.ext ((face p i).trans hi))⟩

end
end TightJoints.SetTheory
