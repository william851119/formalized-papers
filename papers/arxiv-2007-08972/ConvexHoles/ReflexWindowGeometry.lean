import ConvexHoles.ReflexWindowTypes
import ConvexHoles.DoubleWindowGeometry
import ConvexHoles.SignatureWedges

namespace ConvexHoles.ReflexWindow
open Finset Set
open scoped Classical
noncomputable section

/-- In a reflex angular interval the two constituent wedges cover both
closed halfplanes on the inside of its boundary rays. -/
theorem reflex_wedges {c u m v x : Space 2} (one : 0<planarOrientation c u m)
    (two : 0<planarOrientation c m v) (three : 0<planarOrientation c v u) :
    x∈planarWedge c u m ∪ planarWedge c m v ↔ 0≤planarOrientation c u x ∨ 0≤planarOrientation c x v := by
  rw [Set.mem_union,mem_wedge_iff_sides one,mem_wedge_iff_sides two]
  constructor
  · exact fun h=>h.imp And.left And.right
  have rel : planarOrientation c m v * planarOrientation c u x +
      planarOrientation c v u * planarOrientation c m x +
      planarOrientation c u m * planarOrientation c v x=0 := by unfold planarOrientation; ring
  rw [orientation_swap c m x,orientation_swap c v x]
  rintro (hu|hv)
  · by_cases small : planarOrientation c m x≤0
    · exact Or.inl ⟨hu,by linarith⟩
    · have pos := lt_of_not_ge small
      exact Or.inr ⟨pos.le,by nlinarith only [rel,mul_nonneg two.le hu,mul_pos three pos,one]⟩
  · by_cases pos : 0≤planarOrientation c m x
    · exact Or.inr ⟨pos,hv⟩
    · have neg := lt_of_not_ge pos
      exact Or.inl ⟨by nlinarith only [rel,mul_neg_of_pos_of_neg three neg,
        mul_nonpos_of_nonneg_of_nonpos one.le (by linarith : planarOrientation c v x≤0),two],by linarith⟩

/-- It suffices that the four retained vertices lie together in one
verified convex half-plane. The omitted test point may lie anywhere. -/
theorem protected_cycle {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (P : NamedPlane 9) (onto : Function.Surjective P.label) (sub : P.ambient⊆A∪B)
    (left : ∀i : Fin 9,i.val<4 → (P.label i).val∈A)
    (right : ∀i : Fin 9,4 ≤ i.val → (P.label i).val∈B)
    (w : Fin 5 ↪ Fin 9) (k : Fin 5) (h : Bool)
    (known : ∀x∈A∪B,0≤planarOrientation (P.point (lower h)) (P.point (upper h)) x → x∈P.ambient)
    (lo : ∃i,i≠k ∧ (w i).val<4) (hi : ∃i,i≠k ∧ 4 ≤ (w i).val)
    (safe : ∀i,i≠k → (w i).val≠lower h → (w i).val≠upper h →
      turn P (lower h) (upper h) (w i).val=true)
    (cert : FiveCycleCertificate (fun a b c=>tripleSign (P.label a).val (P.label b).val (P.label c).val) w) :
    (dividedHoles A B).Nonempty := by
  let f (i : Fin 5) := (P.label (w i)).val
  let H := Finset.univ.image f
  let Q := H.erase (f k)
  let L := orientationHeight (P.point (lower h)) (P.point (upper h))
  let U := L ⁻¹' Set.Ici 0
  have enum (i) : f i∈H := mem_image_of_mem _ (mem_univ i)
  have inj : Function.Injective f := fun _ _ e=>w.injective (P.label.injective (Subtype.ext e))
  obtain ⟨size,hole⟩ := mem_holes.mp (P.certified_hole onto cert)
  have known' (x) (xp : x∈A∪B) (xu : x∈U) : x∈P.ambient := by
    exact known x xp (by simpa only [U,L,Set.mem_preimage,Set.mem_Ici,orientationHeight_apply] using xu)
  have inside {i : Fin 5} (ik : i≠k) : f i∈U := by
    change 0≤orientationHeight _ _ _
    simp only [orientationHeight_apply]
    change 0≤planarOrientation _ _ (P.label (w i)).val
    rw [←P.point_val]
    by_cases a : (w i).val=lower h
    · simp [a]
    by_cases b : (w i).val=upper h
    · simp [b]
    exact le_of_lt (of_decide_eq_true (safe i ik a b))
  have subH : H⊆A∪B := hole.1.trans sub
  have keep := window_subhole (Convex.affine_preimage L (convex_Ici (0:ℝ))) hole
    (erase_subset (f k) H) ((erase_subset (f k) H).trans subH) (by
      intro x hx
      obtain ⟨ne,mem⟩ := mem_erase.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp mem
      exact inside (fun same=>ne (congrArg f same))) known'
  have four : Q.card=4 := by
    rw [show Q=H.erase (f k) from rfl,card_erase_of_mem (enum k)]
    change H.card=5 at size
    omega
  obtain ⟨i,ik,iA⟩ := lo
  obtain ⟨j,jk,jB⟩ := hi
  apply divided_pentagon_of_convex_extension gp (mem_holes.mpr ⟨four,keep⟩) _
    (subH (enum k)) (by simp [Q])
  · simpa [Q,insert_erase (enum k)] using hole.2.1
  · exact ⟨⟨f i,mem_inter.mpr ⟨mem_erase.mpr ⟨inj.ne ik,enum _⟩,left _ iA⟩⟩,
      ⟨f j,mem_inter.mpr ⟨mem_erase.mpr ⟨inj.ne jk,enum _⟩,right _ jB⟩⟩⟩

end
end ConvexHoles.ReflexWindow
