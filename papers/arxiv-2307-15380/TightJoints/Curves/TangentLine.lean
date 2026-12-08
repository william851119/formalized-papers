import TightJoints.SetTheory.CoordinateFlat
import TightJoints.Curves.Configuration

namespace TightJoints.Curves
open Module SetTheory.Coordinate
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {d : ℕ}

/-- A genuine degree-one irreducible curve through p in a prescribed
nonzero direction. Its ideal is the kernel of the affine parametrization. -/
theorem exists_tangent_line (p v : Point d K) (nonzero : v≠0) :
    ∃l : Curve d K, l.degree=1 ∧ l.Regular p ∧ v∈l.tangent p := by
  let S := AffineSubspace.mk' p (Submodule.span K {v})
  have inside : p∈S := AffineSubspace.self_mem_mk' ..
  let ne : (S : Set (Point d K)).Nonempty := ⟨p,inside⟩
  have dim : finrank K S.direction=1 := by
    rw [AffineSubspace.direction_mk',finrank_span_singleton nonzero]
  let l : Curve d K :=
    { ideal := (flatVariety S ne dim).ideal
      prime := (flatVariety S ne dim).prime
      degree := 1
      positive := Nat.zero_lt_one
      hilbert := ⟨1,0,fun n _=> by
        have eq := (parameters S ne dim).hilbert_function n
        change finrank K (filteredRing (parameters S ne dim).ideal n) = (n+1).choose 1 at eq
        change (finrank K (filteredRing (parameters S ne dim).ideal n):ℤ)=1*(n:ℤ)+1
        simp [eq]⟩ }
  have on := (flatVariety_on S ne dim p).mpr inside
  have tg : l.tangent p=S.direction :=
    (show l.tangent p=(flatVariety S ne dim).tangent p from rfl).trans (flatVariety_tangent S ne dim p on)
  refine ⟨l,rfl,⟨on,tg ▸ dim⟩,?_⟩
  rw [tg,AffineSubspace.direction_mk']
  exact Submodule.mem_span_singleton_self _

namespace Configuration
variable {P L : Type*} (C : Configuration K P L d)

def tangentLine (p : P) (i : Fin d) : Curve d K :=
  (exists_tangent_line (C.point p) (C.direction p i) ((C.independent p).ne_zero i)).choose

theorem tangentLine_spec (p : P) (i : Fin d) :
    (C.tangentLine p i).degree=1 ∧ (C.tangentLine p i).Regular (C.point p) ∧
      C.direction p i∈(C.tangentLine p i).tangent (C.point p) :=
  (exists_tangent_line (C.point p) (C.direction p i) ((C.independent p).ne_zero i)).choose_spec

end Configuration
end
end TightJoints.Curves
