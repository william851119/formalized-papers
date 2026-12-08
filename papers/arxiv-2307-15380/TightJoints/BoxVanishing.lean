import KKEntropy.Joints.Priority

namespace TightJoints
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Nonempty P] {d : ℕ}

/-- Lemma 3.1. The common difference between an incidence weight and the
handicap of its point is indexed by the line. Thus the weight at (p,l) is
h p + c l. A minimum adjusted order of a nonzero jet contradicts the box
conditions on a line through that point. -/
theorem lemma3_1 (C : Configuration K P L d) (h : P → ℝ) (c : L → ℝ)
    (mass : ∀ l, ∑ q ∈ C.linePoints l, (h q + c l) = 1) {n : ℕ}
    {f : Poly (Fin d) K} (degree : f.totalDegree < n)
    (box : ∀ p (a : Exponent d), (∀ i, (a i : ℝ) < n * (h p + c (C.pick p i))) →
      C.jet p a f = 0) : f = 0 := by
  by_contra nonzero
  let bad := (univ ×ˢ boundedExponents d n).filter (fun z : P × Exponent d => C.jet z.1 z.2 f ≠ 0)
  have small (p : P) (a : Exponent d) (nz : C.jet p a f ≠ 0) : a.degree ≤ n :=
    (le_totalDegree (mem_support_iff.mpr nz)).trans ((degree_pull (C.chart p) f).trans degree.le)
  have bad_iff (p : P) (a : Exponent d) : (p,a) ∈ bad ↔ C.jet p a f ≠ 0 := by
    simp only [bad,mem_filter,mem_product,mem_univ,true_and,mem_boundedExponents]
    exact ⟨And.right,fun nz => ⟨small p a nz,nz⟩⟩
  have live : bad.Nonempty := by
    let p := Classical.arbitrary P
    have pnz : pull (C.chart p) f ≠ 0 := fun hz =>
      nonzero ((pull (C.chart p)).injective (hz.trans (map_zero _).symm))
    obtain ⟨a,ha⟩ := support_nonempty.mpr pnz
    exact ⟨(p,a),(bad_iff p a).mpr (mem_support_iff.mp ha)⟩
  let rank (z : P × Exponent d) := (z.2.degree : ℝ) - n * h z.1
  obtain ⟨⟨p,a⟩,ha,least⟩ := exists_min_image bad rank live
  have nz := (bad_iff p a).mp ha
  let r (q : P) := ⌈rank (p,a) + n * h q⌉₊
  have known (q : P) : Vanishes (r q) (C.point q) f := by
    apply (C.vanishes_iff_jets ..).mpr
    intro b early
    by_contra bnz
    have ord := least (q,b) ((bad_iff q b).mpr bnz)
    have lt : (b.degree : ℝ) < rank (p,a) + n * h q := Nat.lt_ceil.mp early
    change rank (p,a) ≤ (b.degree : ℝ) - n * h q at ord
    linarith
  have outside : ∃ i, n * (h p + c (C.pick p i)) ≤ (a i : ℝ) := by
    by_contra! inside
    exact nz (box p a inside)
  obtain ⟨i,hi⟩ := outside
  let l := C.pick p i
  let m := a.degree - a i
  have ai : a i ≤ a.degree := by
    rw [Finsupp.degree_eq_sum]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have per (q : P) : (m : ℝ) + n * (h q + c l) ≤ (r q : ℝ) := by
    have lo := Nat.le_ceil (rank (p,a) + n * h q)
    dsimp [rank] at lo
    change n * (h p + c l) ≤ (a i : ℝ) at hi
    dsimp only [m]
    rw [Nat.cast_sub ai]
    linarith only [lo,hi]
  have total := sum_le_sum (s:=C.linePoints l) (fun q _ => per q)
  rw [sum_add_distrib,←mul_sum,mass,mul_one,sum_const,nsmul_eq_mul,←Nat.cast_mul,←Nat.cast_sum] at total
  have counts : (C.linePoints l).card * m + n ≤ ∑ q ∈ C.linePoints l, r q := by exact_mod_cast total
  apply nz (C.jet_zero_of_line p a i r (n:=f.totalDegree) le_rfl known ?_)
  have smaller := Nat.mul_le_mul_right m (Nat.sub_le (C.linePoints l).card 1)
  change f.totalDegree + ((C.linePoints l).card-1)*m < ∑ q ∈ C.linePoints l, r q
  omega

end
end TightJoints
