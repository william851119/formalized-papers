import RedBlue.Radial
import Mathlib.Data.Finset.Sort

namespace RedBlue
open ConvexHoles Finset Real Set
open scoped Classical
noncomputable section

def ConsecutiveIn {α : Type*} (f : α → ℝ) (S : Finset α) (x y : α) : Prop :=
  f x < f y ∧ ∀ z∈S, f x < f z → ¬f z < f y

/-- Cutting the circular order at a gap of at least half a turn, if such
a gap exists, leaves only short consecutive pairs in the linear order. -/
theorem exists_short_cut {S : Finset (Space 2)} {c : Space 2}
    (gp : GeneralPosition S) (hc : c∈S) :
    ∃ t : ℝ, -π ≤ t ∧ t ≤ π ∧ ∀ x∈S.erase c, ∀ y∈S.erase c,
      ConsecutiveIn (cutAngle t c) (S.erase c) x y → cutAngle t c y < cutAngle t c x + π := by
  by_cases good : ∀ x∈S.erase c, ∀ y∈S.erase c,
    ConsecutiveIn (rawAngle c) (S.erase c) x y → rawAngle c y < rawAngle c x + π
  · have plain : cutAngle (-π) c = rawAngle c := by
      ext z
      exact if_neg (Complex.neg_pi_lt_arg _).not_ge
    exact ⟨-π,le_rfl,by linarith [pi_pos],plain ▸ good⟩
  · push Not at good
    obtain ⟨u,hu,v,hv,next,long⟩ := good
    have diff := next.1
    have ne : u≠v := fun eq => (eq ▸ diff).false
    let t := rawAngle c u
    have lo : -π<t := Complex.neg_pi_lt_arg _
    have hi : t≤π := Complex.arg_le_pi _
    have long' : t+π < rawAngle c v := by
      apply lt_of_le_of_ne long
      intro eq
      have base (x) : cutAngle (-π) c x = rawAngle c x := if_neg (Complex.neg_pi_lt_arg _).not_ge
      apply orientation_nonzero gp hc (mem_erase.mp hu).2 (mem_erase.mp hv).2
        (mem_erase.mp hu).1.symm (mem_erase.mp hv).1.symm ne
      rw [det_cutAngle (-π),base,base,show rawAngle c v-rawAngle c u = π by change rawAngle c u+π = rawAngle c v at eq; linarith,
        sin_pi,mul_zero]
    have lower (z) (hz : z∈S.erase c) : rawAngle c v ≤ cutAngle t c z := by
      unfold cutAngle
      split_ifs with h
      · have zr : -π < rawAngle c z := Complex.neg_pi_lt_arg _
        have vr : rawAngle c v ≤ π := Complex.arg_le_pi _
        linarith
      · exact le_of_not_gt (next.2 z hz (lt_of_not_ge h))
    refine ⟨t,lo.le,hi,?_⟩
    intro x hx y hy _
    linarith [(cutAngle_bounds lo.le hi c y).2,lower x hx]

/-- The sorted list of actual rays around a pivot. All the edges of the
resulting path span empty triangles with the pivot. -/
structure RadialPath (S : Finset (Space 2)) (c : Space 2) where
  ray : Fin (S.erase c).card ≃ ↥(S.erase c)
  cut : ℝ
  cut_lo : -π ≤ cut
  cut_hi : cut ≤ π
  increasing : StrictMono (fun i => cutAngle cut c (ray i))
  clean : ∀ i j, i.val+1 = j.val →
    ∀ z∈S, z∈convexHull ℝ ({c,(ray i : Space 2),(ray j : Space 2)} : Set _) →
      z∈({c,(ray i : Space 2),(ray j : Space 2)} : Finset _)

theorem exists_radial_path {S : Finset (Space 2)} {c : Space 2}
    (gp : GeneralPosition S) (hc : c∈S) : Nonempty (RadialPath S c) := by
  obtain ⟨t,tl,th,short⟩ := exists_short_cut gp hc
  let D := S.erase c
  let f := cutAngle t c
  have inj : InjOn f (D:Set _) := cutAngle_injOn gp hc t
  let e : D ≃ (D.image f) := Equiv.ofBijective (fun p => ⟨f p,mem_image_of_mem _ p.2⟩)
    ⟨fun p q eq => Subtype.ext (inj p.2 q.2 (congrArg Subtype.val eq)),by
      intro p
      obtain ⟨q,hq,eq⟩ := mem_image.mp p.2
      exact ⟨⟨q,hq⟩,Subtype.ext eq⟩⟩
  let O := (D.image f).orderIsoOfFin (card_image_of_injOn inj)
  let ray := O.toEquiv.trans e.symm
  have val (i) : f (ray i) = (O i : ℝ) := congrArg Subtype.val (e.apply_symm_apply _)
  have mono : StrictMono (fun i => f (ray i)) := fun i j ij => by
    change f (ray i) < f (ray j)
    rw [val,val]
    exact O.strictMono ij
  refine ⟨⟨ray,t,tl,th,mono,?_⟩⟩
  intro i j ij
  have lt : i<j := by change i.val<j.val; omega
  have next : ConsecutiveIn f D (ray i) (ray j) := by
    refine ⟨mono lt,?_⟩
    intro z hz bef aft
    obtain ⟨k,hk⟩ := ray.surjective ⟨z,hz⟩
    have ez : (ray k : Space 2) = z := congrArg Subtype.val hk
    rw [←ez] at bef aft
    have b := mono.lt_iff_lt.mp bef
    have a := mono.lt_iff_lt.mp aft
    change i.val<k.val at b
    change k.val<j.val at a
    omega
  exact clean_of_adjacent_angles gp hc (ray i).2 (ray j).2 tl th next.1
    (short _ (ray i).2 _ (ray j).2 next) next.2

end
end RedBlue
