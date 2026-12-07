import ConvexHoles.HexagonViewOrder
import ConvexHoles.HexagonChainOrder
import ConvexHoles.HexagonSectorBoundary

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- The geometric data of an occupied run with two nonconvex end
quadrilaterals. P indexes apices, B indexes the bounding rays. -/
structure RunChainGeometry (n : ℕ) (B P : ℕ→Pt) : Prop where
  size : 2≤n
  first : P 0∈convexHull ℝ ({B 0,B 1,P 1}:Set Pt)
  last : ∀i,i+2=n → P (i+1)∈convexHull ℝ ({B (i+1),B n,P i}:Set Pt)
  neighbor : ∀ i, 0 < i → i+1 < n →
    P i∈convexHull ℝ ({B i,B (i+1),P (i-1),P (i+1)}:Set Pt)
  base : ∀ i j, i<n → j<n → 0<planarOrientation (B i) (B (i+1)) (P j)

private theorem hull_forbids_after {T : Set Pt} {x p : Pt} (inside : p∈convexHull ℝ T)
    (allAfter : ∀z∈T,0<planarOrientation x p z) : False := by
  have sub : T⊆orientationHeight x p ⁻¹' Set.Ioi 0 := fun z hz => by
    change 0<orientationHeight x p z
    simpa using allAfter z hz
  have strict : 0<orientationHeight x p p := convexHull_min sub ((convex_Ioi _).affine_preimage _) inside
  simpa using strict

private theorem hull_forbids_before {T : Set Pt} {x p : Pt} (inside : p∈convexHull ℝ T)
    (allBefore : ∀z∈T,0<planarOrientation x z p) : False := by
  have sub : T⊆orientationHeight x p ⁻¹' Set.Iio 0 := fun z hz => by
    change orientationHeight x p z<0
    rw [orientationHeight_apply,orientation_swap]
    exact neg_neg_of_pos (allBefore z hz)
  have strict : orientationHeight x p p<0 := convexHull_min sub ((convex_Iio _).affine_preimage _) inside
  simpa using strict

/-- In angular order from a retained vertex, or from either endpoint of
the run, each directed edge of the new chain faces the observer to its
left. Omitting an endpoint in its own view avoids a direction of zero. -/
theorem RunChainGeometry.view {n : ℕ} {B P : ℕ→Pt} (h : RunChainGeometry n B P)
    {V : Finset Pt} (gp : GeneralPosition V) {x : Pt} (xv : x∈V)
    (base_mem : ∀i,i≤n → B i∈V) (apex_mem : ∀i,i<n → P i∈V)
    (bp : ∀i j,i≤n → j<n → B i≠P j)
    (pp : ∀i j,i<n → j<n → i≠j → P i≠P j)
    (xp : ∀i,i<n → x≠P i) (xb : ∀ i, 0 < i → i < n → x≠B i)
    (s : Pt→ℝ) (order : ∀a∈V,∀b∈V,a≠x → b≠x →
      (0<planarOrientation x a b ↔ s a<s b))
    (omitted : ∀i,i<n → x≠B i → x≠B (i+1) → ¬InCone (P i) (B i) (B (i+1)) x) :
    (∀i j,i<j → j<n → 0<planarOrientation x (P i) (P j)) ∧
    (x≠B 0 → 0<planarOrientation x (B 0) (P 0)) ∧
    (x≠B n → 0<planarOrientation x (P (n-1)) (B n)) := by
  have size := h.size
  have pview (i j) (hi : i<n) (hj : j<n) :=
    order _ (apex_mem i hi) _ (apex_mem j hj) (xp i hi).symm (xp j hj).symm
  have bview (i j) (hi : i≤n) (hj : j<n) (bx : x≠B i) :=
    order _ (base_mem i hi) _ (apex_mem j hj) bx.symm (xp j hj).symm
  have rview (j i) (hj : j<n) (hi : i≤n) (bx : x≠B i) :=
    order _ (apex_mem j hj) _ (base_mem i hi) (xp j hj).symm bx.symm
  have apart {a b} (av : a∈V) (bv : b∈V) (ax : a≠x) (bx : b≠x) (ab : a≠b) : s a≠s b := by
    intro eq
    rcases lt_or_gt_of_ne (orientation_nonzero gp xv av bv ax.symm bx.symm ab) with neg|pos
    · exact ((order _ bv _ av bx ax).mp (by rw [orientation_swap]; exact neg_pos.mpr neg)).ne eq.symm
    · exact ((order _ av _ bv ax bx).mp pos).ne eq
  have gap (i) (hi : i<n) (xa : x≠B i) (xc : x≠B (i+1)) : s (B i)<s (P i) ∨ s (P i)<s (B (i+1)) := by
    by_contra! bad
    have ls := lt_of_le_of_ne bad.1 (apart (apex_mem i hi) (base_mem i hi.le) (xp i hi).symm xa.symm (bp _ _ hi.le hi).symm)
    have rs := lt_of_le_of_ne bad.2 (apart (base_mem (i+1) hi) (apex_mem i hi) xc.symm (xp i hi).symm (bp _ _ hi hi))
    apply omitted i hi xa xc
    exact ⟨orientation_cyclic x (P i) (B i) ▸ (rview i i hi hi.le xa).mpr ls,
      (orientation_cyclic (P i) x (B (i+1))).symm ▸ (bview (i+1) i hi hi xc).mpr rs⟩
  have direction (i) (hi : i+1<n) : s (P i)<s (P (i+1)) := by
    apply chain_increasing (s ∘ B) (s ∘ P) (n:=n) _ _ _ _ _ _ i hi
    · intro j hj
      exact apart (apex_mem j (by omega)) (apex_mem _ hj) (xp j (by omega)).symm (xp _ hj).symm (pp j _ (by omega) hj (by omega))
    · intro j hj next
      exact gap j (by omega) (xb j hj (by omega)) (xb _ (by omega) next)
    · intro j hj next a b right
      by_contra! no
      have prev : s (P (j-1))<s (P j) := lt_of_le_of_ne no
        (apart (apex_mem _ (by omega)) (apex_mem _ (by omega)) (xp _ (by omega)).symm (xp _ (by omega)).symm
          (pp (j-1) j (by omega) (by omega) (by omega)))
      apply hull_forbids_before (x:=x) (h.neighbor j hj next)
      rintro z (rfl|rfl|rfl|e)
      exacts [(bview j j (by omega) (by omega) (xb j hj (by omega))).mpr a,
        (bview _ j (by omega) (by omega) (xb _ (by omega) next)).mpr b,
        (pview _ j (by omega) (by omega)).mpr prev,Set.mem_singleton_iff.mp e ▸ (pview _ j next (by omega)).mpr right]
    · intro j hj next a b left
      by_contra! no
      have after : s (P j)<s (P (j+1)) := lt_of_le_of_ne no
        (apart (apex_mem _ (by omega)) (apex_mem _ next) (xp _ (by omega)).symm (xp _ next).symm
          (pp j (j+1) (by omega) next (by omega)))
      apply hull_forbids_after (x:=x) (h.neighbor j hj next)
      rintro z (rfl|rfl|rfl|e)
      exacts [(rview j j (by omega) (by omega) (xb j hj (by omega))).mpr a,
        (rview j _ (by omega) (by omega) (xb _ (by omega) next)).mpr b,
        (pview j _ (by omega) (by omega)).mpr left,Set.mem_singleton_iff.mp e ▸ (pview j _ (by omega) next).mpr after]
    · intro one fall back
      by_cases xx : x=B 0
      · subst x
        have weak := ((mem_triangle_iff_sides (h.base 0 1 (by omega) one)).mp h.first).2.2
        rw [orientation_cyclic] at weak
        have strict := weak.lt_of_ne (orientation_nonzero gp xv (apex_mem 0 (by omega)) (apex_mem 1 one)
          (xp 0 (by omega)) (xp 1 one) (pp 0 1 (by omega) one (by decide))).symm
        exact fall.asymm ((pview 0 1 (by omega) one).mp strict)
      · have front := (gap 0 (by omega) xx (xb 1 (by omega) one)).resolve_right back.asymm
        apply hull_forbids_before (x:=x) h.first
        rintro z (rfl|rfl|e)
        exacts [(bview 0 0 (by omega) (by omega) xx).mpr front,(bview 1 0 (by omega) (by omega) (xb 1 (by omega) one)).mpr back,
          Set.mem_singleton_iff.mp e ▸ (pview 1 0 one (by omega)).mpr fall]
    · intro j eq fall back
      have jr : j+1<n := by omega
      have b' := xb (j+1) (by omega) jr
      by_cases xx : x=B n
      · subst x
        have ori : 0<planarOrientation (B (j+1)) (B n) (P j) := by simpa [eq] using h.base (j+1) j jr (by omega)
        have weak := ((mem_triangle_iff_sides ori).mp (h.last j eq)).2.1
        have strict := weak.lt_of_ne (orientation_nonzero gp xv (apex_mem j (by omega)) (apex_mem _ jr)
          (xp j (by omega)) (xp _ jr) (pp j _ (by omega) jr (by omega))).symm
        exact fall.asymm ((pview j (j+1) (by omega) jr).mp strict)
      · have front := (gap (j+1) jr b' (by simpa [eq] using xx)).resolve_left back.asymm
        apply hull_forbids_after (x:=x) (h.last j eq)
        rintro z (rfl|rfl|e)
        exacts [(rview (j+1) _ jr (by omega) b').mpr back,(rview (j+1) n jr le_rfl xx).mpr (by simpa [eq] using front),
          Set.mem_singleton_iff.mp e ▸ (pview (j+1) j jr (by omega)).mpr fall]
  have monotone (i j : ℕ) (ij : i<j) (small : j<n) : s (P i)<s (P j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases same : i=j
      · exact same ▸ direction j small
      · exact (ih (by omega) (by omega)).trans (direction j small)
  refine ⟨fun i j ij hj => (pview i j (by omega) hj).mpr (monotone i j ij hj),?_,?_⟩
  · intro x₀
    apply (bview 0 0 (by omega) (by omega) x₀).mpr
    by_contra! rev
    have wrong := lt_of_le_of_ne rev (apart (apex_mem 0 (by omega)) (base_mem 0 (by omega)) (xp 0 (by omega)).symm
      x₀.symm (bp 0 0 (by omega) (by omega)).symm)
    have after := (gap 0 (by omega) x₀ (xb 1 (by omega) (by omega))).resolve_left wrong.asymm
    apply hull_forbids_after (x:=x) h.first
    rintro z (rfl|rfl|e)
    exacts [(rview 0 0 (by omega) (by omega) x₀).mpr wrong,(rview 0 1 (by omega) (by omega) (xb _ (by omega) (by omega))).mpr after,
      Set.mem_singleton_iff.mp e ▸ (pview 0 1 (by omega) (by omega)).mpr (direction 0 (by omega))]
  · intro xn
    let j := n-2
    have eq : j+2=n := by dsimp [j]; omega
    have one : n-1=j+1 := by omega
    have js : j+1<n := by omega
    rw [one]
    apply (rview (j+1) n js le_rfl xn).mpr
    by_contra! rev
    have wrong := lt_of_le_of_ne rev (apart (base_mem n le_rfl) (apex_mem _ js) xn.symm (xp _ js).symm (bp n _ le_rfl js))
    have bx := xb (j+1) (by omega) js
    have prior := (gap (j+1) js bx (by simpa [eq] using xn)).resolve_right (by simpa [eq] using wrong.asymm)
    apply hull_forbids_before (x:=x) (h.last j eq)
    rintro z (rfl|rfl|e)
    exacts [(bview _ _ (by omega) js bx).mpr prior,(bview n _ le_rfl js xn).mpr wrong,
      Set.mem_singleton_iff.mp e ▸ (pview j (j+1) (by omega) js).mpr (direction j js)]

end
end ConvexHoles.Hexagon
