import TightJoints.Curves.Derivative
import KKEntropy.Joints.Priority

namespace TightJoints.Curves.Configuration

open Kakeya MvPolynomial Finset KKEntropy.Joints
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d : ℕ} (C : TightJoints.Curves.Configuration K P L d)

/-- A possible independent derivative condition. Tied priorities can be
visited together since only strictly earlier conditions are used. -/
def tests (n : ℕ) (z : P → ℝ) (p : P) : Finset (Exponent d) :=
  (boundedExponents d n).filter fun a => ∀ i : Fin d,
    (∑ q∈C.curvePoints (C.pick p i), previous n (z q) (priority n (z p) a.degree)) ≤
      C.cost (C.pick p i)*n+((C.curvePoints (C.pick p i)).card-C.cost (C.pick p i))*(a.degree-a i)

/-- The weighted-priority case of the general vanishing argument. Choosing
the least priority with a nonzero coefficient realizes the induction. -/
theorem zero_of_tests [Nonempty P] {n : ℕ} {z : P → ℝ} (positive : ∀ p,0<z p)
    {f : Poly (Fin d) K} (degree : f.totalDegree≤n)
    (conditions : ∀ p, ∀ a∈C.tests n z p,C.derivative p a f=0) : f=0 := by
  classical
  by_contra nonzero
  let bad := (univ ×ˢ boundedExponents d n).filter
    (fun b : P × Exponent d => C.coefficient b.1 b.2 f≠0)
  have bad_mem (p : P) (a : Exponent d) : (p,a)∈bad ↔ a.degree≤n ∧ C.coefficient p a f≠0 := by
    simp [bad]
  have some_bad : bad.Nonempty := by
    let p := Classical.arbitrary P
    have nz : pull (C.chart p) f≠0 := fun h =>
      nonzero ((pull (C.chart p)).injective (h.trans (map_zero _).symm))
    obtain ⟨a,ha⟩ := support_nonempty.mpr nz
    exact ⟨(p,a),(bad_mem p a).2 ⟨(le_totalDegree ha).trans ((degree_pull ..).trans degree),
      mem_support_iff.mp ha⟩⟩
  obtain ⟨⟨p,a⟩,member,minimum⟩ := exists_min_image bad
    (fun b => priority n (z b.1) b.2.degree) some_bad
  obtain ⟨ad,notzero⟩ := (bad_mem ..).1 member
  let t := priority n (z p) a.degree
  have nonpos : t≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast ad)) (positive p).le
  have known (q : P) : Vanishes (previous n (z q) t) (C.point q) f := by
    apply (C.vanishes_iff_coefficients ..).2
    intro b early
    by_contra bnz
    have bd := early.le.trans (previous_le (positive q).le nonpos)
    exact (not_lt_of_ge (minimum (q,b) ((bad_mem ..).2 ⟨bd,bnz⟩)))
      ((lt_previous (positive q)).1 early)
  have lower_zero : Vanishes a.degree (C.point p) f := by
    apply (C.vanishes_iff_coefficients ..).2
    intro b early
    apply (C.vanishes_iff_coefficients ..).1 (known p) b
    apply (lt_previous (positive p)).2
    exact (div_lt_div_iff_of_pos_right (positive p)).2 (sub_lt_sub_right (by exact_mod_cast early) _)
  have top := C.derivative_top p a f lower_zero
  by_cases test : a∈C.tests n z p
  · exact notzero (top.symm.trans (conditions p a test))
  · obtain ⟨i,line⟩ : ∃ i, C.cost (C.pick p i)*n+((C.curvePoints (C.pick p i)).card-C.cost (C.pick p i))*(a.degree-a i) <
        ∑ q∈C.curvePoints (C.pick p i), previous n (z q) t := by
      simpa only [tests,mem_filter,mem_boundedExponents,ad,true_and,not_forall,not_le,t] using test
    exact notzero (top.symm.trans (C.derivative_zero_of_curve p a i _ degree
      (fun q => previous_le (positive q).le nonpos) known line))

end
end TightJoints.Curves.Configuration
