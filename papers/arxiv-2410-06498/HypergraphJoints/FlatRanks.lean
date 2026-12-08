import HypergraphJoints.Allocation
import KKEntropy.FlatCountsClock
import TightJoints.SetTheory.CoordinateFlat

namespace HypergraphJoints.Pattern.Configuration
open TightJoints.SetTheory.Coordinate
open KKEntropy.Questions.FlatCounts Finset Function
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r→Type*} (C : Configuration K H P L)

def sites (i : Fin r) (l : L i) := univ.filter fun p=> C.point p∈C.flat i l

def flatParameters (i : Fin r) (l : L i) :=
  parameters (C.flat i l) (C.flat_nonempty i l) (C.flat_dimension i l)

def coordinates (i : Fin r) (l : L i) (q : C.sites i l) := (C.flatParameters i l).retract (C.point q)

theorem param_coordinates (i : Fin r) (l : L i) (q : C.sites i l) :
    (C.flatParameters i l).param (C.coordinates i l q)=C.point q := by
  have inside := (mem_filter.mp q.prop).2
  have range : C.point q∈Set.range (C.flatParameters i l).param := by
    rw [flatParameters,param_range]
    exact inside
  obtain ⟨v,h⟩ := range
  simp only [coordinates,←h,(C.flatParameters i l).left v]

theorem coordinates_injective (i : Fin r) (l : L i) : Injective (C.coordinates i l) := by
  intro x y eq
  exact Subtype.ext (C.point_injective ((C.param_coordinates i l x).symm.trans
    ((congrArg (C.flatParameters i l).param eq).trans (C.param_coordinates i l y))))

/-- The rank increments of the successive orders at p on this flat.
The chart is fixed for measuring ranks, and an affine chart centered
at p can be used later when selecting actual derivatives. -/
def rankCount (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) (i : Fin r) (l : L i) : ℕ :=
  if hp : p∈C.sites i l then Jets.assigned (C.coordinates i l) (fun q=>tag q.val)
    (fun q=>a q.val) n ⟨p,hp⟩ else 0

theorem rankCount_at (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (i : Fin r) (l : L i) (p : C.sites i l) :
    C.rankCount tag a n p.val i l=
      Jets.assigned (C.coordinates i l) (fun q=>tag q.val) (fun q=>a q.val) n p := by
  simp only [rankCount,dif_pos p.prop]

theorem rankCount_off (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) (i : Fin r) (l : L i)
    (off : C.point p∉C.flat i l) : C.rankCount tag a n p i l=0 := by
  simp [rankCount,sites,off]

/-- Lemma 4.1 on a flat containing a marked point. -/
theorem lemma4_1 (tag : P→ℕ) (inj : Injective tag) (a : P→ℤ) (n : ℕ) (i : Fin r) (l : L i)
    (touched : (C.sites i l).Nonempty) :
    (∑p,C.rankCount tag a n p i l)=(n+H.dim i).choose (H.dim i) := by
  letI : Nonempty (C.sites i l) := touched.to_subtype
  let f (p : P) := C.rankCount tag a n p i l
  have eq : (∑p,f p)=∑p∈C.sites i l,f p := (sum_subset (subset_univ _) (fun p _ h=>by simp [f,rankCount,h])).symm
  rw [eq,←(C.sites i l).sum_coe_sort f]
  simp only [f,rankCount_at]
  exact Jets.assigned_total _ _ (inj.comp Subtype.val_injective) _ _

/-- Lemma 4.2 with the explicit cutoff n; it suffices that one incident
point has handicap more than n above the chosen point. -/
theorem lemma4_2 (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (i : Fin r) (l : L i) (p q : C.sites i l)
    (far : a p.val<a q.val-n) : C.rankCount tag a n p.val i l=0 := by
  rw [rankCount_at]
  exact Jets.assigned_bounded _ _ _ _ (q:=q) far

/-- Lemma 4.3, monotonicity with respect to every relative handicap on F. -/
theorem lemma4_3 (tag : P→ℕ) (a b : P→ℤ) (n : ℕ) (i : Fin r) (l : L i) (p : C.sites i l)
    (relative : ∀q : C.sites i l,a p.val-a q.val≤b p.val-b q.val) :
    C.rankCount tag a n p.val i l≤C.rankCount tag b n p.val i l := by
  rw [rankCount_at,rankCount_at]
  exact Jets.assigned_mono _ _ _ _ _ relative

end
end HypergraphJoints.Pattern.Configuration
