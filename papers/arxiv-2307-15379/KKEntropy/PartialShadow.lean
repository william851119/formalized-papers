import KKEntropy.MarkedShearer

namespace KKEntropy.Questions
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {A H : Finset (Finset V)} {k d : ℕ}

/-- Each member contains at least d of the facets in H. -/
def PartialShadow (A H : Finset (Finset V)) (d : ℕ) : Prop :=
  ∀ D∈A, d≤(H.filter fun E => E⊆D).card

def eligible (D : Finset V) (H : Finset (Finset V)) := D.filter fun v => D.erase v∈H

theorem erase_rep {D E : Finset V} (sub : E⊆D) (sz : D.card=E.card+1) :
    ∃ v∈D,D.erase v=E := by
  obtain ⟨v,eq⟩ := card_eq_one.mp (show (D\E).card=1 by rw [card_sdiff_of_subset sub,sz]; omega)
  have key (x : V) : (x∈D ∧ x∉E) ↔ x=v := by
    rw [←mem_sdiff,eq,mem_singleton]
  have hv := (key v).mpr rfl
  refine ⟨v,hv.1,?_⟩
  ext x
  have := key x
  grind

theorem eligible_faces (D : Finset V) (un : ∀ E∈H,D.card=E.card+1) :
    (eligible D H).image D.erase=H.filter fun E => E⊆D := by
  ext E
  constructor
  · rintro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hv).2,erase_subset ..⟩
  · intro h
    obtain ⟨inH,sub⟩ := mem_filter.mp h
    obtain ⟨v,hv,rfl⟩ := erase_rep sub (un E inH)
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,inH⟩,rfl⟩

theorem partial_marking (hd : 0<d) (ua : ∀ D∈A,D.card=k+d) (uh : ∀ E∈H,E.card=k+d-1)
    (inc : PartialShadow A H d) : ∃ M : Marking A k d, ∀ D v,v∈M.mark D → D.val.erase v∈H := by
  classical
  have ex (D : A) : ∃ I⊆eligible D.val H,I.card=d := by
    apply exists_subset_card_eq
    have := inc D D.property
    rw [←eligible_faces D.val (fun E h => by rw [ua _ D.property,uh _ h]; omega)] at this
    exact this.trans card_image_le
  choose f sub sz using ex
  let M : Marking A k d :=
    { mark := f
      sub := fun D => (sub D).trans (filter_subset ..)
      marked := sz
      other := fun D => by rw [card_sdiff_of_subset ((sub D).trans (filter_subset ..)),ua _ D.property,sz D]; omega }
  exact ⟨M,fun D v h => (mem_filter.mp (sub D h)).2⟩

/-- The non-asymptotic Shearer estimate in the discussion after Theorem 5.4.
Here r=k+d and d is the required number of facets. -/
theorem partial_shadow_shearer [Fintype V] (hd : 0<d) (ua : ∀ D∈A,D.card=k+d)
    (uh : ∀ E∈H,E.card=k+d-1) (inc : PartialShadow A H d) (ne : A.Nonempty) :
    (A.card*(k.factorial*d.factorial))^(d-1) ≤ (H.card*(k+d-1).factorial)^d := by
  obtain ⟨M,good⟩ := partial_marking hd ua uh inc
  let S (j : Fin d) : Finset (Fin (k+d)) := univ.erase (Fin.natAdd k j)
  have cover (i : Fin (k+d)) : d-1≤(univ.filter (fun j => i∈S j)).card := by
    by_cases ex : ∃ j,Fin.natAdd k j=i
    · obtain ⟨j,rfl⟩ := ex
      have eq : (univ.filter (fun l => Fin.natAdd k j∈S l))=univ.erase j := by
        ext l; simp [S,eq_comm]
      rw [eq,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    · have eq : (univ.filter (fun l => i∈S l))=univ := by
        ext l
        simp [S,show i≠Fin.natAdd k l from fun eq => ex ⟨l,eq.symm⟩]
      simp [eq]
  have size (j : Fin d) : (S j).card=k+d-1 := by simp [S]
  have inH (j : Fin d) (z : M.Label) : (S j).image (M.word z)∈H := by
    change (univ.erase _).image _∈H
    rw [image_erase (M.injective_word z),M.word_set]
    apply good z.1
    rw [←M.right_set z]
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have result := marked_shearer M ne S (fun _ => H) (d-1) cover (fun j E h => (uh E h).trans (size j).symm) inH
  simpa [size] using result

end
end KKEntropy.Questions
