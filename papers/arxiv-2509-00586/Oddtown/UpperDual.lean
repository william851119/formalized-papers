import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace Oddtown
open Matrix Module
open scoped Classical
noncomputable section

/-- A nonzero residue modulo p lifts to a unit modulo p^a. -/
theorem unit_of_reduction {p a : ℕ} [Fact p.Prime] (ha : 0<a)
    (x : ZMod (p^a)) (hx : (ZMod.castHom (dvd_pow_self p (by omega : a≠0)) (ZMod p)) x ≠ 0) :
    IsUnit x := by
  haveI : NeZero (p^a) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out ha]
  intro div
  apply hx
  rw [←ZMod.natCast_zmod_val x,map_natCast]
  exact (ZMod.natCast_eq_zero_iff ..).mpr div

/-- Lift a right inverse for the selected independent rows over the prime
field to a right inverse over the prime-power ring. -/
theorem primePower_right_inverse {p a : ℕ} [Fact p.Prime] (ha : 0<a)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix ι κ (ZMod (p^a)))
    (ind : LinearIndependent (ZMod p)
      (M.map (ZMod.castHom (dvd_pow_self p (by omega : a≠0)) (ZMod p))).row) :
    ∃ W : Matrix κ ι (ZMod (p^a)), M*W=1 := by
  let φ := ZMod.castHom (dvd_pow_self p (by omega : a≠0)) (ZMod p)
  let A := M.map φ
  have full : A.rank=Fintype.card ι := ind.rank_matrix
  have onto : Function.Surjective A.mulVec := by
    apply (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (S:=LinearMap.range A.mulVecLin) ?_))
    simpa only [Matrix.rank,Module.finrank_pi] using full
  obtain ⟨B,invB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
  choose C lifts using fun i j => ZMod.castHom_surjective (dvd_pow_self p (by omega : a≠0)) (B i j)
  let X : Matrix κ ι (ZMod (p^a)) := Matrix.of C
  let D := M*X
  have reduced : φ.mapMatrix D=1 := by
    have lifted : X.map φ=B := Matrix.ext lifts
    change (M*X).map φ=1
    rw [Matrix.map_mul]
    change A*X.map φ=1
    rw [lifted,invB]
  have det : IsUnit D.det := by
    apply unit_of_reduction ha
    change φ D.det ≠ 0
    rw [φ.map_det,reduced,Matrix.det_one]
    exact one_ne_zero
  exact ⟨X*D⁻¹,by rw [←Matrix.mul_assoc]; exact D.mul_nonsing_inv det⟩

end
end Oddtown
