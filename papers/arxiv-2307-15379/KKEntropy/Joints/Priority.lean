import KKEntropy.Joints.LocalJets
import Kakeya.IndexCounts
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace KKEntropy.Joints
open Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d : ℕ}

/-- Priority of the r-th derivative order at a point of weight w. -/
def priority (n : ℕ) (w : ℝ) (r : ℕ) := ((r:ℝ)-n)/w

/-- The number of nonnegative orders with strictly earlier priority at a
point of weight w, before the order with score t. When t≤0 this is ≤n. -/
def previous (n : ℕ) (w t : ℝ) : ℕ := ⌈(n:ℝ)+t*w⌉₊

theorem lt_previous {n s : ℕ} {w t : ℝ} (hw : 0<w) :
    s<previous n w t ↔ priority n w s<t := by
  rw [previous,Nat.lt_ceil,priority,div_lt_iff₀ hw]
  constructor <;> intro h <;> linarith

theorem previous_le {n : ℕ} {w t : ℝ} (hw : 0≤w) (ht : t≤0) : previous n w t ≤ n := by
  rw [previous,Nat.ceil_le]
  linarith only [mul_nonpos_of_nonpos_of_nonneg ht hw]

namespace Configuration
variable (C : Configuration K P L d)

/-- A possible independent derivative condition. Tied priorities can be
visited together since only strictly earlier conditions are used. -/
def tests (n : ℕ) (z : P → ℝ) (p : P) : Finset (Exponent d) :=
  (boundedExponents d n).filter fun a => ∀ i : Fin d,
    (∑ q∈C.linePoints (C.pick p i), previous n (z q) (priority n (z p) a.degree)) ≤
      n+((C.linePoints (C.pick p i)).card-1)*(a.degree-a i)

/-- The weighted-priority case of the general vanishing argument. Choosing
the least priority with a nonzero coefficient realizes the induction. -/
theorem zero_of_tests [Nonempty P] {n : ℕ} {z : P → ℝ} (positive : ∀ p,0<z p)
    {f : Poly (Fin d) K} (degree : f.totalDegree≤n)
    (conditions : ∀ p, ∀ a∈C.tests n z p,C.jet p a f=0) : f=0 := by
  classical
  by_contra nonzero
  let bad := (univ ×ˢ boundedExponents d n).filter
    (fun b : P × Exponent d => C.jet b.1 b.2 f≠0)
  have bad_mem (p : P) (a : Exponent d) : (p,a)∈bad ↔ a.degree≤n ∧ C.jet p a f≠0 := by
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
    apply (C.vanishes_iff_jets ..).2
    intro b early
    by_contra bnz
    have bd := early.le.trans (previous_le (positive q).le nonpos)
    exact (not_lt_of_ge (minimum (q,b) ((bad_mem ..).2 ⟨bd,bnz⟩)))
      ((lt_previous (positive q)).1 early)
  by_cases test : a∈C.tests n z p
  · exact notzero (conditions p a test)
  · obtain ⟨i,line⟩ : ∃ i, n+((C.linePoints (C.pick p i)).card-1)*(a.degree-a i) <
        ∑ q∈C.linePoints (C.pick p i), previous n (z q) t := by
      simpa only [tests,mem_filter,mem_boundedExponents,ad,true_and,not_forall,not_le,t] using test
    exact notzero (C.jet_zero_of_line p a i _ degree known line)

end Configuration
end
end KKEntropy.Joints
