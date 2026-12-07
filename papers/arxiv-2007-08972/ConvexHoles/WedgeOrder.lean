import ConvexHoles.WedgeComparison

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The source rotates the dividing line to vertical and orders the wedges
where they meet it, starting at the top. -/
def raySlope (c x : Space 2) : ℝ := (x 1-c 1)/(x 0-c 0)

def forwardRays (A : Finset (Space 2)) (c : Space 2) :=
  A.filter (fun a => c 0<a 0)

/-- Zero-based index of the wedge containing a point on the right.
Boundary rays are counted on their upper side. General position excludes
this convention for the opposite-color points used in the proof. -/
def wedgeIndex (A : Finset (Space 2)) (c x : Space 2) : ℕ :=
  ((forwardRays A c).filter (fun a => raySlope c x<raySlope c a)).card

def wedgeOccupants (A B : Finset (Space 2)) (c : Space 2) (i : ℕ) :=
  B.filter (fun b => wedgeIndex A c b=i)

theorem rightmost_inner {A : Finset (Space 2)} (nonconv : ¬ConvexPosition A) :
    ∃ c∈A, c∉(convexHull ℝ (A : Set _)).extremePoints ℝ ∧
    ∀a∈A, a∉(convexHull ℝ (A : Set _)).extremePoints ℝ → a 0≤c 0 := by
  let S := A.filter (fun a => a∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
  have ex : S.Nonempty := by
    by_contra empty
    apply nonconv
    intro a ha
    by_contra notex
    exact empty ⟨a,mem_filter.mpr ⟨ha,notex⟩⟩
  obtain ⟨c,cs,maximal⟩ := exists_max_image S (fun a => a 0) ex
  exact ⟨c,(mem_filter.mp cs).1,(mem_filter.mp cs).2,fun a ha hn => maximal a (mem_filter.mpr ⟨ha,hn⟩)⟩

theorem orientation_eq_slope_difference {c x y : Space 2} (hx : c 0≠x 0) (hy : c 0≠y 0) :
    planarOrientation c x y=(x 0-c 0)*(y 0-c 0)*(raySlope c y-raySlope c x) := by
  dsimp [planarOrientation,raySlope]
  field_simp [sub_ne_zero.mpr hx.symm,sub_ne_zero.mpr hy.symm]

theorem raySlope_ne {V : Finset (Space 2)} (gp : GeneralPosition V)
    {c x y : Space 2} (hc : c∈V) (hx : x∈V) (hy : y∈V)
    (cx : c 0≠x 0) (cy : c 0≠y 0) (xy : x≠y) : raySlope c x≠raySlope c y := by
  intro eq
  apply orientation_nonzero gp hc hx hy (fun e => cx (congrArg (fun p : Space 2 => p 0) e))
    (fun e => cy (congrArg (fun p : Space 2 => p 0) e)) xy
  simp [orientation_eq_slope_difference cx cy,eq]

theorem orientation_pos_iff_slope_lt {c x y : Space 2} (hx : c 0<x 0) (hy : c 0<y 0) :
    0<planarOrientation c x y ↔ raySlope c x<raySlope c y := by
  rw [orientation_eq_slope_difference hx.ne hy.ne,mul_pos_iff_of_pos_left
    (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)),sub_pos]

theorem wedgeIndex_eq_iff (A : Finset (Space 2)) (c x y : Space 2) :
    wedgeIndex A c x=wedgeIndex A c y ↔
      ∀a∈forwardRays A c, (raySlope c x<raySlope c a ↔ raySlope c y<raySlope c a) := by
  let S (p : Space 2) := (forwardRays A c).filter (fun a => raySlope c p<raySlope c a)
  have subset {p q} (le : raySlope c p≤raySlope c q) : S q⊆S p := by
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,le.trans_lt (mem_filter.mp ha).2⟩
  have iff : S x=S y ↔ ∀a∈forwardRays A c, (raySlope c x<raySlope c a ↔ raySlope c y<raySlope c a) := by
    constructor
    · intro eq a ha
      have mem : a∈S x ↔ a∈S y := eq ▸ Iff.rfl
      simpa [S,ha] using mem
    · intro h
      apply filter_congr
      exact h
  refine ⟨fun eq => iff.mp ?_,fun h => congrArg Finset.card (iff.mpr h)⟩
  rcases le_total (raySlope c x) (raySlope c y) with lo|hi
  · exact (eq_of_subset_of_card_le (subset lo) eq.le).symm
  · exact eq_of_subset_of_card_le (subset hi) eq.ge

theorem sum_wedge_occupants (A B : Finset (Space 2)) (c : Space 2) :
    ∑ i∈range ((forwardRays A c).card+1),(wedgeOccupants A B c i).card=B.card := by
  symm
  apply card_eq_sum_card_fiberwise
  intro b _
  exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le ..))

/-- A forward wedge meets each vertical line on the right in the closed
interval bounded by the two ray slopes, including both endpoints. -/
theorem wedge_as_slope_interval {c u v p : Space 2}
    (hu : c 0<u 0) (hv : c 0<v 0) (hp : c 0<p 0)
    (order : raySlope c u<raySlope c v) :
    p∈planarWedge c u v ↔ raySlope c u≤raySlope c p ∧ raySlope c p≤raySlope c v := by
  rw [mem_wedge_iff_sides ((orientation_pos_iff_slope_lt hu hv).mpr order),
    orientation_eq_slope_difference hu.ne hp.ne,orientation_eq_slope_difference hp.ne hv.ne,
    mul_nonneg_iff_of_pos_left (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hp)),
    mul_nonneg_iff_of_pos_left (mul_pos (sub_pos.mpr hp) (sub_pos.mpr hv)),sub_nonneg,sub_nonneg]

/-- Between consecutive forward rays the index fiber consists of the
actual points in that angular sector, excluding the upper boundary ray. -/
theorem wedgeIndex_neighbors {A : Finset (Space 2)} {c u v p : Space 2}
    (ua : u∈forwardRays A c) (va : v∈forwardRays A c) (hp : c 0<p 0)
    (uv : raySlope c u<raySlope c v) (off : raySlope c p≠raySlope c v)
    (adj : ∀a∈forwardRays A c, raySlope c u<raySlope c a → raySlope c v≤raySlope c a) :
    wedgeIndex A c p=wedgeIndex A c u ↔ p∈planarWedge c u v := by
  rw [wedgeIndex_eq_iff,wedge_as_slope_interval (mem_filter.mp ua).2 (mem_filter.mp va).2 hp uv]
  constructor
  · intro h
    exact ⟨le_of_not_gt (fun below => (lt_irrefl _ ((h u ua).mp below))),((h v va).mpr uv).le⟩
  · rintro ⟨lo,hi⟩ a ha
    exact ⟨fun lt => lo.trans_lt lt,fun lt => (lt_of_le_of_ne hi off).trans_le (adj a ha lt)⟩

theorem wedgeIndex_zero {A : Finset (Space 2)} {c u p : Space 2}
    (ua : u∈forwardRays A c) (highest : ∀a∈forwardRays A c,raySlope c a≤raySlope c u) :
    wedgeIndex A c p=0 ↔ raySlope c u≤raySlope c p := by
  rw [wedgeIndex,card_eq_zero,filter_eq_empty_iff]
  constructor
  · intro h
    exact le_of_not_gt (h ua)
  · intro h a ha
    exact not_lt.mpr ((highest a ha).trans h)

theorem wedgeIndex_last {A : Finset (Space 2)} {c u p : Space 2}
    (ua : u∈forwardRays A c) (lowest : ∀a∈forwardRays A c,raySlope c u≤raySlope c a) :
    wedgeIndex A c p=(forwardRays A c).card ↔ raySlope c p<raySlope c u := by
  rw [wedgeIndex,Finset.card_filter_eq_iff]
  exact ⟨fun all => all u ua,fun lo a ha => lo.trans_le (lowest a ha)⟩

end
end ConvexHoles
