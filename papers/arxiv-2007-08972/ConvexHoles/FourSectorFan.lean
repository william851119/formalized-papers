import ConvexHoles.CriticalFanChart
import ConvexHoles.SignatureRealization

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- Five ordered rays bound four primitive sectors in a convex angular
window. A right point in the window belongs to precisely one sector. -/
structure FourSectorFan (A B : Finset (Space 2)) (c : Space 2) (W : Set (Space 2)) where
  ray : Fin 5 ↪ Space 2
  ray_mem : ∀i,ray i∈A
  ray_inside : ∀i,ray i∈W
  ray_ne : ∀i,ray i≠c
  inside : ∀i : Fin 4,planarWedge c (ray i.castSucc) (ray i.succ) ⊆ W
  clean : ∀i : Fin 4,∀x∈A,x∈planarWedge c (ray i.castSucc) (ray i.succ) →
    x=c ∨ x=ray i.castSucc ∨ x=ray i.succ
  partition : ∀x∈B,x∈W → ∃! i : Fin 4,x∈planarWedge c (ray i.castSucc) (ray i.succ)
  side_size : ∀ l h : Fin 5,l.val+3=h.val →
    (A.filter (·∈planarWedge c (ray l) (ray h))).card=5
  between : ∀ l h : Fin 5,∀ i : Fin 4,l ≤ i.castSucc → i.succ≤h →
    planarWedge c (ray i.castSucc) (ray i.succ) ⊆ planarWedge c (ray l) (ray h)

/-- In a convex window whose left part consists of its apex and five left
points, sorting the four slopes gives the four actual geometric sectors. -/
theorem four_sector_fan {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (apart : Disjoint A B) {c a b : Space 2} (ca : c∈A) (aa : a∈A) (ba : b∈A)
    (ac : a≠c) (bc : b≠c) (ab : a≠b)
    (card : (A.filter (·∈planarWedge c a b)).card=6)
    (convex : ConvexPosition (A.filter (·∈planarWedge c a b))) :
    Nonempty (FourSectorFan A B c (planarWedge c a b)) := by
  let W := planarWedge c a b
  let C := A.filter (·∈W)
  let S := C.erase c
  have cc : c∈C := mem_filter.mpr ⟨ca,(wedge_vertices ..).1⟩
  have as_ : a∈S := mem_erase.mpr ⟨ac,mem_filter.mpr ⟨aa,(wedge_vertices ..).2.1⟩⟩
  have bs : b∈S := mem_erase.mpr ⟨bc,mem_filter.mpr ⟨ba,(wedge_vertices ..).2.2⟩⟩
  have sA : S⊆A := (erase_subset ..).trans (filter_subset ..)
  have ce := (extreme_iff_not_in_erase cc).mp (convex c cc)
  obtain ⟨f,t,low,high⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (S : Set (Space 2))) (S.finite_toSet.isClosed_convexHull ℝ) ce
  have before (x) (xs : x∈S) : f x<f c := (low x (subset_convexHull ℝ _ xs)).trans high
  have nz : -f.toLinearMap≠0 := by
    intro zero
    have eq := neg_eq_zero.mp zero
    have bad := before a as_
    change f.toLinearMap a<f.toLinearMap c at bad
    simp [eq] at bad
  obtain ⟨E,eq⟩ := chart_of_functional (-f.toLinearMap) nz
  let s (p : Space 2) := raySlope (E c) (E p)
  have right (x) (xs : x∈S) : E c 0<E x 0 := by simpa [eq] using before x xs
  have gp' := generalPosition_linear_image E (A∪B) gp
  have cm := Finset.mem_union_left B ca
  have neSlope {x y : Space 2} (xm : x∈A∪B) (ym : y∈A∪B)
      (xr : E c 0<E x 0) (yr : E c 0<E y 0) (ne : x≠y) : s x≠s y :=
    raySlope_ne gp' (mem_image_of_mem _ cm) (mem_image_of_mem _ xm) (mem_image_of_mem _ ym)
      xr.ne yr.ne (E.injective.ne ne)
  have inj : Set.InjOn s (S : Set _) := by
    intro x hx y hy eq
    by_contra neq
    exact neSlope (Finset.mem_union_left B (sA hx)) (Finset.mem_union_left B (sA hy))
      (right x hx) (right y hy) neq eq
  have scard : S.card=5 := by
    dsimp only [S]
    rw [card_erase_of_mem cc]
    change C.card=6 at card
    omega
  obtain ⟨e,mono⟩ := sorted_labeling S s inj scard
  let q : Fin 5 ↪ Space 2 := e.toEmbedding.trans (Function.Embedding.subtype _)
  have qs (i) : q i∈S := (e i).property
  have qval (i) : q i=(e i).val := rfl
  have strict : StrictMono (s ∘ q) := mono
  have surj {x} (xs : x∈S) : ∃i,q i=x := ⟨e.symm ⟨x,xs⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  let J (i : Fin 4) := planarWedge c (q i.castSucc) (q i.succ)
  have sector (i : Fin 4) (x) (xr : E c 0<E x 0) :
      x∈J i ↔ s (q i.castSucc)≤s x ∧ s x≤s (q i.succ) := by
    rw [show J i=planarWedge c (q i.castSucc) (q i.succ) from rfl,←critical_wedge_image E]
    exact wedge_as_slope_interval (right _ (qs _)) (right _ (qs _)) xr (strict Fin.castSucc_lt_succ)
  have inside (i : Fin 4) : J i ⊆ W :=
    planarWedge_subset_of_endpoints (mem_filter.mp (mem_erase.mp (qs i.castSucc)).2).2
      (mem_filter.mp (mem_erase.mp (qs i.succ)).2).2
  have interval (l h : Fin 5) (lt : l<h) {x : Space 2} (xr : E c 0<E x 0) :
      x∈planarWedge c (q l) (q h) ↔ s (q l)≤s x ∧ s x≤s (q h) := by
    rw [←critical_wedge_image E]
    exact wedge_as_slope_interval (right _ (qs _)) (right _ (qs _)) xr (strict lt)
  have within (l h : Fin 5) : planarWedge c (q l) (q h) ⊆ W :=
    planarWedge_subset_of_endpoints (mem_filter.mp (mem_erase.mp (qs l)).2).2
      (mem_filter.mp (mem_erase.mp (qs h)).2).2
  refine ⟨⟨q,fun i=>sA (qs i),fun i=>(mem_filter.mp (mem_erase.mp (qs i)).2).2,
    fun i=>(mem_erase.mp (qs i)).1,inside,?_,?_,?_,?_⟩⟩
  · intro i x xa xj
    by_cases xc : x=c
    · exact Or.inl xc
    have xs : x∈S := mem_erase.mpr ⟨xc,mem_filter.mpr ⟨xa,inside i xj⟩⟩
    obtain ⟨k,rfl⟩ := surj xs
    obtain ⟨l,r⟩ := (sector i _ (right _ xs)).mp xj
    have kl : i.castSucc≤k := strict.le_iff_le.mp l
    have kr : k ≤ i.succ := strict.le_iff_le.mp r
    have cases : k=i.castSucc ∨ k=i.succ := by
      change i.val≤k.val at kl
      change k.val ≤ i.val+1 at kr
      rcases show k.val=i.val ∨ k.val=i.val+1 by omega with h|h
      exacts [Or.inl (Fin.ext h),Or.inr (Fin.ext h)]
    exact Or.inr (cases.imp (congrArg q) (congrArg q))
  · intro x xb xw
    have xa : x∉A := fun xa=>Finset.disjoint_left.mp apart xa xb
    have xc : x≠c := fun e=>xa (e ▸ ca)
    have xr := (critical_wedge_forward E (right _ as_) (right _ bs) xw).resolve_left xc
    have neq (i) : s x≠s (q i) := neSlope (Finset.mem_union_right A xb)
      (Finset.mem_union_left B (sA (qs i))) xr (right _ (qs i)) (fun e=>xa (e ▸ sA (qs i)))
    have ax := surj as_
    have bx := surj bs
    have extremes (j k : Fin 5) (between : s (q j)≤s x ∧ s x≤s (q k)) :
        s (q 0)≤s x ∧ s x≤s (q 4) :=
      ⟨(strict.monotone (Fin.zero_le j)).trans between.1,
        between.2.trans (strict.monotone (Fin.le_last k))⟩
    have wide : s (q 0)≤s x ∧ s x≤s (q 4) := by
      obtain ⟨j,hj⟩ := ax
      obtain ⟨k,hk⟩ := bx
      rcases lt_or_gt_of_ne (fun h=>ab (inj as_ bs h)) with lt|gt
      · apply extremes j k
        rw [hj,hk]
        exact (wedge_as_slope_interval (right _ as_) (right _ bs) xr lt).mp
          ((critical_wedge_image E ..).mpr xw)
      · apply extremes k j
        rw [hj,hk]
        exact (wedge_as_slope_interval (right _ bs) (right _ as_) xr gt).mp
          ((critical_wedge_image E ..).mpr (wedge_swap c a b ▸ xw))
    have ex : ∃i : Fin 4,x∈J i := by
      by_cases one : s x≤s (q 1)
      · exact ⟨0,(sector 0 x xr).mpr ⟨wide.1,one⟩⟩
      by_cases two : s x≤s (q 2)
      · exact ⟨1,(sector 1 x xr).mpr ⟨(lt_of_not_ge one).le,two⟩⟩
      by_cases three : s x≤s (q 3)
      · exact ⟨2,(sector 2 x xr).mpr ⟨(lt_of_not_ge two).le,three⟩⟩
      · exact ⟨3,(sector 3 x xr).mpr ⟨(lt_of_not_ge three).le,wide.2⟩⟩
    obtain ⟨i,hit⟩ := ex
    refine ⟨i,hit,fun j jhit=>?_⟩
    have uniq (j k : Fin 4) (jj : x∈J j) (kk : x∈J k) (lt : j<k) : False := by
      obtain ⟨_,hi⟩ := (sector j x xr).mp jj
      obtain ⟨lo,_⟩ := (sector k x xr).mp kk
      have step : j.succ≤k.castSucc := by change j.val+1≤k.val; exact lt
      exact (lt_of_le_of_ne hi (neq j.succ)).not_ge ((strict.monotone step).trans lo)
    exact le_antisymm (le_of_not_gt (uniq i j hit jhit)) (le_of_not_gt (uniq j i jhit hit))

  · intro l h span
    have lt : l<h := by change l.val<h.val; omega
    obtain ⟨skip,idx⟩ : ∃ skip : Fin 5,∀j : Fin 5,(l≤j ∧ j≤h) ↔ j≠skip := by
      by_cases low : l.val=0
      · have left : l=0 := Fin.ext low
        have right : h=3 := Fin.ext (by omega)
        subst l h
        exact ⟨4,by decide⟩
      · have left : l=1 := Fin.ext (by have := h.isLt; omega)
        have right : h=4 := Fin.ext (by have := h.isLt; omega)
        subst l h
        exact ⟨0,by decide⟩
    have eqC : A.filter (·∈planarWedge c (q l) (q h))=C.erase (q skip) := by
      ext x
      constructor
      · intro mem
        obtain ⟨xa,xw⟩ := mem_filter.mp mem
        refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨xa,within l h xw⟩⟩
        intro e
        subst x
        obtain ⟨sl,sr⟩ := (interval l h lt (right _ (qs skip))).mp xw
        exact ((idx skip).mp ⟨strict.le_iff_le.mp sl,strict.le_iff_le.mp sr⟩) rfl
      · intro mem
        obtain ⟨ne,xc⟩ := mem_erase.mp mem
        refine mem_filter.mpr ⟨(mem_filter.mp xc).1,?_⟩
        by_cases center : x=c
        · exact center ▸ (wedge_vertices ..).1
        have xs : x∈S := mem_erase.mpr ⟨center,xc⟩
        obtain ⟨j,e⟩ := surj xs
        subst x
        obtain ⟨jl,jr⟩ := (idx j).mpr (fun e=>ne (congrArg q e))
        exact (interval l h lt (right _ (qs j))).mpr ⟨strict.monotone jl,strict.monotone jr⟩
    rw [eqC,card_erase_of_mem (mem_erase.mp (qs skip)).2]
    change C.card=6 at card
    omega
  · intro l h i lo hi
    have gap : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have lt := lo.trans_lt (gap.trans_le hi)
    apply planarWedge_subset_of_endpoints
    · exact (interval l h lt (right _ (qs i.castSucc))).mpr ⟨strict.monotone lo,strict.monotone (gap.le.trans hi)⟩
    · exact (interval l h lt (right _ (qs i.succ))).mpr ⟨strict.monotone (lo.trans gap.le),strict.monotone hi⟩

end
end ConvexHoles
