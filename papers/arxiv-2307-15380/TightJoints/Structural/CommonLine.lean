import TightJoints.Structural.AxisTranslation
import TightJoints.Structural.ChartTransition
import TightJoints.Structural.SliceSupport
import TightJoints.Structural.SharedPlanes

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

omit [Fintype P] [Fintype L] in
/-- The actual homogeneous slice and both of its expansions, even over a
finite field. Formal Hasse derivatives commute with the change of basis,
and translating the line parameter preserves nonzero polynomial restriction. -/
theorem transport_top {M : ℝ} {pr : Precision d M} {n : ℕ} {p q : P} {i j : Fin d}
    {a : Exponent d} {f : Poly (Fin d) K} (top : TopLayer C M pr n p i f a)
    (common : C.pick p i=C.pick q j) : Nonempty (TransportedLayer C p q i j f a) := by
  obtain ⟨A,t,same,changePoly,coords⟩ := joint_transition p q i j common
  let e := pull A.toAffineEquiv
  let s := a.degree
  let r := a i
  let fp := pull (C.chart p) f
  let fq := shift (t • axis j) (pull (C.chart q) f)
  let hp := homogeneousComponent s fp
  let hq := homogeneousComponent s fq
  have eH : e hq=hp := (pull_homogeneous A s fq).trans (congrArg (homogeneousComponent s) (changePoly f))
  have localInfo (u : Exponent d) : u∈hp.support ↔ C.jet p u f≠0 ∧ u.degree=s := by
    rw [support_homogeneousComponent,mem_filter,mem_support_iff]
    rfl
  have cap (u : Exponent d) (hu : u∈hp.support) : u i≤r :=
    top.maximal u ((localInfo ..).mp hu).2 ((localInfo ..).mp hu).1
  have transport (k : ℕ) : e (hasse (Finsupp.single j k) hq)=hasse (Finsupp.single i k) hp := by
    rw [←eH]
    exact (axis_hasse_pull A i j same k hq).symm
  have remoteCap (u : Exponent d) (hu : u∈hq.support) : u j≤r := by
    by_contra! large
    have kill := higher_slice_zero i hp (fun v hv => (cap v hv).trans_lt large)
    have zero := e.injective ((transport (u j)).trans (kill.trans (map_zero e).symm))
    have nz := mem_support_iff.mp hu
    apply nz
    rw [←top_coefficient j u hq,zero,coeff_zero]
  let gp := hasse (Finsupp.single i r) hp
  let gq := hasse (Finsupp.single j r) hq
  have aaa : a∈hp.support := (localInfo a).mpr ⟨top.nonzero,rfl⟩
  have nzp : gp≠0 := by
    intro h
    apply (mem_support_iff.mp aaa)
    rw [←top_coefficient i a hp,show hasse (Finsupp.single i (a i)) hp=0 from h,coeff_zero]
  refine ⟨⟨e,gp,gq,nzp,transport r,fun b hb => ?_,fun b hb => ?_,coords⟩⟩
  · obtain ⟨_,u,hu,ui,er⟩ := slice_support i r hp cap hb
    exact ⟨u,((localInfo u).mp hu).2,ui,((localInfo u).mp hu).1,er⟩
  · obtain ⟨bj,u,hu,uj,er⟩ := slice_support j r hq remoteCap hb
    change u∈(homogeneousComponent s fq).support at hu
    rw [support_homogeneousComponent,mem_filter,mem_support_iff] at hu
    obtain ⟨nonzero,us⟩ := hu
    have decomp : b+Finsupp.single j r=u := by rw [er,←uj,Finsupp.erase_add_single]
    refine ⟨bj,?_,shifted_nonzero_on_axis j bj r t (pull (C.chart q) f) (decomp ▸ nonzero)⟩
    rw [er,erase_degree,erase_degree,us,uj]

end
end TightJoints.Structural
