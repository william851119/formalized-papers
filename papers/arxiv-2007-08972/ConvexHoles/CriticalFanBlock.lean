import ConvexHoles.CriticalFanChart

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- When the deleted vertex lies outside a primitive sector, extend that
sector to three successive original wedges in the remaining half-plane. -/
theorem critical_three_wedge_block {A : Finset (Space 2)} (gp : GeneralPosition A)
    (size : 6≤A.card) {c e u v : Space 2} (ca : c∈A) (ea : e∈A)
    (ua : u∈A) (va : v∈A) (ce : c≠e) (cu : c≠u) (cv : c≠v) (uv : u≠v)
    (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (convex : ConvexPosition (A.erase e)) (away : e∉planarWedge c u v)
    (clean : ∀x∈A,x∈planarWedge c u v → x=c ∨ x=u ∨ x=v) :
    ∃ a∈A, ∃ b∈A,a≠c ∧ b≠c ∧ a≠b ∧
      planarWedge c u v ⊆ planarWedge c a b ∧
      (A.filter (·∈planarWedge c a b)).card=5 ∧
      ConvexPosition (A.filter (·∈planarWedge c a b)) := by
  obtain ⟨E,behind,forward⟩ := critical_deleted_chart ea ca ce inner convex
  let S := (A.erase e).erase c
  let s (x : Space 2) := raySlope (E c) (E x)
  have cmem : c∈A.erase e := mem_erase.mpr ⟨ce,ca⟩
  have us : u∈S := mem_erase.mpr ⟨cu.symm,mem_erase.mpr ⟨fun eq => away (eq ▸ (wedge_vertices c u v).2.1),ua⟩⟩
  have vs : v∈S := mem_erase.mpr ⟨cv.symm,mem_erase.mpr ⟨fun eq => away (eq ▸ (wedge_vertices c u v).2.2),va⟩⟩
  have sa : S ⊆ A := (erase_subset ..).trans (erase_subset ..)
  have right (x) (xs : x∈S) : E c 0<E x 0 := forward x xs
  have inj : Set.InjOn s (S : Set (Space 2)) := by
    intro x hx y hy eq
    by_contra ne
    have gp' := generalPosition_linear_image E A gp
    exact raySlope_ne gp' (mem_image_of_mem _ ca) (mem_image_of_mem _ (sa hx))
      (mem_image_of_mem _ (sa hy)) (right x hx).ne (right y hy).ne (E.injective.ne ne) eq
  have interval (a b x : Space 2) (ha : a∈S) (hb : b∈S) (hx : x∈S) (ab : s a<s b) :
      x∈planarWedge c a b ↔ s a≤s x ∧ s x≤s b := by
    rw [←critical_wedge_image E]
    exact wedge_as_slope_interval (right _ ha) (right _ hb) (right _ hx) ab
  let T := S.image s
  have large : 4≤T.card := by
    rw [show T.card=S.card from card_image_of_injOn inj]
    dsimp [S]
    rw [card_erase_of_mem cmem,card_erase_of_mem ea]
    omega
  have cut {j k : Space 2} (js : j∈S) (ks : k∈S) (order : s j<s k)
      (sym : planarWedge c j k=planarWedge c u v)
      (clear : ∀x∈A,x∈planarWedge c j k → x=c ∨ x=j ∨ x=k) :
      ∃ a∈A, ∃ b∈A,a≠c ∧ b≠c ∧ a≠b ∧
        planarWedge c u v ⊆ planarWedge c a b ∧
        (A.filter (·∈planarWedge c a b)).card=5 ∧ ConvexPosition (A.filter (·∈planarWedge c a b)) := by
    have none (t) (tT : t∈T) (le : s j≤t) (ge : t≤s k) : t=s j ∨ t=s k := by
      obtain ⟨x,xs,rfl⟩ := mem_image.mp tT
      have mem := (interval j k x js ks xs order).mpr ⟨le,ge⟩
      exact ((clear x (sa xs) mem).resolve_left (mem_erase.mp xs).1).imp (congrArg s) (congrArg s)
    obtain ⟨v',strict,mem,ex,idx,lo,hi⟩ := four_consecutive_slopes T large
      (mem_image_of_mem _ js) (mem_image_of_mem _ ks) order none
    choose w ws sw using fun i => mem_image.mp (mem i)
    let a := w 0
    let b := w 3
    have asc : s a<s b := by simpa [a,b,sw] using strict (by decide : (0:Fin 4)<3)
    have br (x : Space 2) (xs : x∈S) : x∈planarWedge c a b ↔ v' 0≤s x ∧ s x≤v' 3 := by
      simpa [a,b,sw] using interval a b x (ws 0) (ws 3) xs asc
    have jIn : j∈planarWedge c a b := (br _ js).mpr <| by
      rw [←lo]; exact ⟨strict.monotone (Fin.zero_le _),strict.monotone (Fin.le_last _)⟩
    have kIn : k∈planarWedge c a b := (br _ ks).mpr <| by
      rw [←hi]; exact ⟨strict.monotone (Fin.zero_le _),strict.monotone (Fin.le_last _)⟩
    have avoid : e∉planarWedge c a b := by
      intro inside
      exact (critical_wedge_forward E (right _ (ws 0)) (right _ (ws 3)) inside).elim
        ce.symm (not_lt.mpr behind)
    have incl : A.filter (·∈planarWedge c a b) ⊆ A.erase e :=
      fun x hx => mem_erase.mpr ⟨fun eq => avoid (eq ▸ (mem_filter.mp hx).2),(mem_filter.mp hx).1⟩
    have points : A.filter (·∈planarWedge c a b) = insert c (Finset.univ.image w) := by
      ext x
      constructor
      · intro hx
        by_cases xc : x=c
        · exact mem_insert.mpr (Or.inl xc)
        · have xs : x∈S := mem_erase.mpr ⟨xc,incl hx⟩
          have h := (br _ xs).mp (mem_filter.mp hx).2
          obtain ⟨i,equal⟩ := ex _ (mem_image_of_mem _ xs) h.1 h.2
          exact mem_insert.mpr <| Or.inr <| mem_image.mpr ⟨i,mem_univ _,inj (ws i) xs ((sw i).trans equal)⟩
      · intro hx
        rcases mem_insert.mp hx with rfl|memx
        · exact mem_filter.mpr ⟨ca,(wedge_vertices ..).1⟩
        · obtain ⟨i,_,rfl⟩ := mem_image.mp memx
          refine mem_filter.mpr ⟨sa (ws i),(br _ (ws i)).mpr ?_⟩
          rw [sw]; exact ⟨strict.monotone (Fin.zero_le _),strict.monotone (Fin.le_last _)⟩
    have missing : c∉Finset.univ.image w := by
      rintro hx
      obtain ⟨i,_,eq⟩ := mem_image.mp hx
      exact (mem_erase.mp (ws i)).1 eq
    have winj : Function.Injective w := by
      intro i k eq
      exact strict.injective (by rw [←sw,←sw,eq])
    refine ⟨a,sa (ws 0),b,sa (ws 3),(mem_erase.mp (ws 0)).1,(mem_erase.mp (ws 3)).1,
      fun eq => asc.ne (congrArg s eq),sym ▸ planarWedge_subset_of_endpoints jIn kIn,?_,?_⟩
    · rw [points,Finset.card_insert_of_notMem missing,card_image_of_injective _ winj,card_univ,Fintype.card_fin]
    · intro x hx
      exact inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr incl))
        ⟨subset_convexHull ℝ _ hx,convex x (incl hx)⟩
  rcases lt_or_gt_of_ne (fun eq => uv (inj us vs eq)) with l|r
  · exact cut us vs l rfl clean
  · refine cut vs us r (wedge_swap c v u) ?_
    intro x xa xw
    exact (clean x xa (wedge_swap c v u ▸ xw)).imp_right Or.symm

end
end ConvexHoles
