import TightJoints.Curves.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finite

namespace TightJoints.Curves.Curve

open Module MvPolynomial LinearMap Finset
noncomputable section
variable {d : ℕ} {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (C : Curve d K)

/-- Multiplication by a nonzero restriction embeds the lower filtered piece
into the kernel of every quotient which kills its multiples. -/
private theorem filtered_intersection (L : C.Ring →ₗ[K] W) (f : Ambient d K)
    (nonzero : f ∉ C.ideal) (killed : ∀ x, L (C.restrict f * x) = 0) (n : ℕ) :
    finrank K (range (L.domRestrict (filteredRing C.ideal (n + f.totalDegree)))) +
      finrank K (filteredRing C.ideal n) ≤ finrank K (filteredRing C.ideal (n + f.totalDegree)) := by
  let A := filteredRing C.ideal n
  let B := filteredRing C.ideal (n + f.totalDegree)
  let T := L.domRestrict B
  let m : A →ₗ[K] B := ((LinearMap.mulLeft K (C.restrict f)).domRestrict A).codRestrict B
    (fun x => by
      change C.restrict f * x.val ∈ filteredRing C.ideal (n + f.totalDegree)
      rw [Nat.add_comm n]
      exact C.filtered_mul (C.mem_filtered (f := f) le_rfl) x.property)
  have nz : C.restrict f ≠ 0 := fun eq => nonzero (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  have inj : Function.Injective m := by
    intro x y eq
    exact Subtype.ext (mul_left_cancel₀ nz (congrArg Subtype.val eq))
  have subset : range m ≤ ker T := by
    rintro _ ⟨x, rfl⟩
    exact killed x.val
  have le := Submodule.finrank_mono subset
  rw [finrank_range_of_inj inj] at le
  exact (Nat.add_le_add_left le _).trans T.finrank_range_add_finrank_ker.le

/-- Hilbert-function proof of the affine Bézout bound used in Proposition 2.12.
Every independent family in a quotient killing f has length at most deg(C)·deg(f). -/
theorem independent_intersection (L : C.Ring →ₗ[K] W) (onto : Function.Surjective L)
    (f : Ambient d K) (nonzero : f ∉ C.ideal) (killed : ∀ x, L (C.restrict f * x) = 0)
    {k : ℕ} (v : Fin k → W) (li : LinearIndependent K v) : k ≤ C.degree * f.totalDegree := by
  classical
  obtain ⟨b, n₀, hp⟩ := C.hilbert
  have lifts (i : Fin k) : ∃ g : Ambient d K, L (C.restrict g) = v i :=
    (onto.comp (Ideal.Quotient.mkₐ_surjective K C.ideal)) (v i)
  choose g rep using lifts
  let n := max n₀ (univ.sup fun i => (g i).totalDegree)
  let B := filteredRing C.ideal (n + f.totalDegree)
  let T := L.domRestrict B
  have inside (i : Fin k) : v i ∈ range T := by
    have le : (g i).totalDegree ≤ n := (le_sup (f := fun j => (g j).totalDegree) (mem_univ i)).trans
      (le_max_right ..)
    exact ⟨⟨C.restrict (g i), C.mem_filtered (le.trans (Nat.le_add_right ..))⟩, rep i⟩
  let v' (i : Fin k) : range T := ⟨v i, inside i⟩
  have independent : LinearIndependent K v' := LinearIndependent.of_comp (range T).subtype li
  have bound : k ≤ finrank K (range T) := by simpa using independent.fintype_card_le_finrank
  have dims := C.filtered_intersection L f nonzero killed n
  have total := (Nat.add_le_add_right bound (finrank K (filteredRing C.ideal n))).trans dims
  have niz : n₀ ≤ n := le_max_left ..
  have intBound : (k : ℤ) + finrank K (filteredRing C.ideal n) ≤
      finrank K (filteredRing C.ideal (n + f.totalDegree)) := by exact_mod_cast total
  rw [hp n niz, hp _ (niz.trans (Nat.le_add_right ..)), Nat.cast_add] at intBound
  exact_mod_cast (show (k : ℤ) ≤ (C.degree : ℤ) * f.totalDegree by linarith only [intBound])

/-- The intersection scheme of an affine curve with a hypersurface which
does not contain it is finite and has degree at most the product of degrees. -/
theorem bezout_quotient (f : Ambient d K) (nonzero : f ∉ C.ideal) :
    let I := Ideal.span {C.restrict f}
    FiniteDimensional K (C.Ring ⧸ I) ∧ finrank K (C.Ring ⧸ I) ≤ C.degree * f.totalDegree := by
  let I := Ideal.span {C.restrict f}
  let π := Ideal.Quotient.mkₐ K I
  have killed (x : C.Ring) : π (C.restrict f * x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right x _ (Ideal.subset_span (Set.mem_singleton _)))
  have upper : Module.rank K (C.Ring ⧸ I) ≤ (C.degree * f.totalDegree : ℕ) := by
    by_contra! lt
    have dim := Cardinal.natCast_add_one_le_iff.mpr lt
    obtain ⟨v, li⟩ := exists_linearIndependent_of_le_rank (R := K) (M := C.Ring ⧸ I)
      (n := C.degree * f.totalDegree + 1) (by simpa using dim)
    have le := C.independent_intersection π.toLinearMap (Ideal.Quotient.mkₐ_surjective K I) f nonzero killed v li
    omega
  have finite : FiniteDimensional K (C.Ring ⧸ I) :=
    Module.rank_lt_aleph0_iff.mp (upper.trans_lt Cardinal.natCast_lt_aleph0)
  letI := finite
  exact ⟨finite, by exact_mod_cast ((Module.finrank_eq_rank K (C.Ring ⧸ I)).le.trans upper)⟩

end
end TightJoints.Curves.Curve
