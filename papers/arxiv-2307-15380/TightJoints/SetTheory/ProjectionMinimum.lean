import TightJoints.SetTheory.Systems
import TightJoints.SetTheory.PartialBound

namespace TightJoints.SetTheory
open KKEntropy KKEntropy.Questions Finset
open scoped Classical
noncomputable section

/-- Taking line flats in Definition 7.2 gives exactly a certificate for the
partial-shadow problem on the same two families. -/
theorem line_system_iff {d δ m : ℕ} (hd : 0<d) (A H : Finset (Finset ℕ)) (size : A.card=m) :
    JointSystem (r:=1) (fun _ => 1) (fun _ => d) δ A (fun _ => H) ↔ Certificate (d+δ) m δ A H := by
  simp only [JointSystem,dimension,Fin.sum_univ_one,one_mul]
  constructor
  · rintro ⟨un,joints⟩
    have u := un (0 : Fin 1)
    have c := fun P hP => (line_joint_iff hd H P u).mp (joints P hP)
    exact ⟨size,fun P hP => (c P hP).1,u,fun P hP => by simpa using (c P hP).2⟩
  · intro cert
    exact ⟨fun _ => cert.uniform_shadow,fun P hP => (line_joint_iff hd H P cert.uniform_shadow).mpr
      ⟨cert.uniform_top P hP,by simpa using cert.available P hP⟩⟩

/-- Appending the same δ fresh labels to every set gives an admissible
projected system without increasing the number of facets. Consequently the
maximum printed in Question 7.3 always occurs already at δ=0. -/
theorem projection_le_unprojected (d m δ : ℕ) (hd : 0<d) :
    partialMinimum (d+δ) m δ≤partialMinimum d m 0 := by
  obtain ⟨A,H,cert,size⟩ := minimum_certified d m 0 hd
  let e : ℕ ↪ ℕ := ⟨fun i => i+δ,fun _ _ eq => Nat.add_right_cancel eq⟩
  let pad (S : Finset ℕ) := S.map e∪range δ
  have dis (S : Finset ℕ) : Disjoint (S.map e) (range δ) := by
    apply disjoint_left.mpr
    intro x hx hr
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact (Nat.not_lt_of_ge (Nat.le_add_left δ y)) (mem_range.mp hr)
  have card (S : Finset ℕ) : (pad S).card=S.card+δ := by
    unfold pad
    rw [card_union_of_disjoint (dis S),card_range,card_map]
  have inj : Function.Injective pad := by
    intro S T eq
    apply map_injective e
    exact (union_sdiff_cancel_right (dis S)).symm.trans
      ((congrArg (fun B => B\range δ) eq).trans (union_sdiff_cancel_right (dis T)))
  have c : Certificate (d+δ) m δ (A.image pad) (H.image pad) := by
    constructor
    · simpa [card_image_of_injective _ inj] using cert.top_size
    · rintro _ h; obtain ⟨S,hS,rfl⟩ := mem_image.mp h; rw [card,cert.uniform_top _ hS]
    · rintro _ h; obtain ⟨S,hS,rfl⟩ := mem_image.mp h; rw [card,cert.uniform_shadow _ hS]; omega
    · rintro _ h
      obtain ⟨S,hS,rfl⟩ := mem_image.mp h
      have le := cert.available S hS
      simp only [Nat.sub_zero] at le
      simpa only [Nat.add_sub_cancel] using le.trans (card_le_card_of_injOn pad
        (t:=(H.image pad).filter (fun E => E⊆pad S))
        (fun E hE => by
          obtain ⟨inH,sub⟩ := mem_filter.mp hE
          exact mem_filter.mpr ⟨mem_image_of_mem _ inH,union_subset_union (map_subset_map.mpr sub) Subset.rfl⟩)
        inj.injOn)
  have bound := Nat.sInf_le (s:=achievable (d+δ) m δ) ⟨_,_,c,rfl⟩
  change sInf (achievable (d+δ) m δ)≤partialMinimum d m 0
  simpa only [card_image_of_injective _ inj,size] using bound

/-- The literal disjoint-complements condition of Definition 7.2 does not
imply containment of the chosen facets, as required in Section 7.1. -/
theorem definition7_2_containment :
    let P : Finset ℕ := {0,1,2}
    let E : Finset ℕ := {0,1}
    let F : Finset ℕ := {2,3}
    Disjoint (P\E) (P\F) ∧ E.card=2 ∧ F.card=2 ∧ P.card=3 ∧
      (({E,F} : Finset (Finset ℕ)).filter (fun S => S⊆P)).card=1 := by decide

end
end TightJoints.SetTheory
