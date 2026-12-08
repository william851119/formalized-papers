import TightJoints.Curves.MixedJet
import KKEntropy.Joints.Axis

namespace TightJoints.Curves

open Module Finset MvPolynomial KKEntropy.Joints
noncomputable section
variable {d : ℕ} {K : Type*} [Field K]

/-- Strict order includes only the zero operator at order zero. -/
def lower (d : ℕ) (K : Type*) [Field K] : ℕ → Submodule K (Module.End K (Ambient d K))
  | 0 => ⊥
  | n+1 => operators d K n

theorem lower_mul {a b : ℕ} {D E : Module.End K (Ambient d K)}
    (hd : D ∈ lower d K a) (he : E ∈ operators d K b) : D*E ∈ lower d K (a+b) := by
  cases a with
  | zero =>
    have eq : D = 0 := by simpa [lower] using hd
    simp [eq]
  | succ a =>
    rw [Nat.succ_add]
    exact operators_mul hd he

theorem mul_lower {a b : ℕ} {D E : Module.End K (Ambient d K)}
    (hd : D ∈ operators d K a) (he : E ∈ lower d K b) : D*E ∈ lower d K (a+b) := by
  cases b with
  | zero =>
    have eq : E = 0 := by simpa [lower] using he
    simp [eq]
  | succ b => exact operators_mul hd he

private theorem axis_symbol (i : Fin d) (b : Fin d →₀ ℕ) :
    monomialValue (axis i : Point d K) b =
      (if b = Finsupp.single i b.degree then 1 else 0) := by
  classical
  by_cases h : ∀ j, j ≠ i → b j = 0
  · have eq : b = Finsupp.single i (b i) := by
      ext j
      by_cases e : j=i
      · simp [e]
      · simp [Finsupp.single_eq_of_ne e, h j e]
    have sz := congrArg Finsupp.degree eq
    simp only [Finsupp.degree_single] at sz
    rw [sz, if_pos eq]
    unfold monomialValue
    rw [prod_eq_single i]
    · simp [axis]
    · intro j _ hj; simp [h j hj]
    · simp
  · push Not at h
    obtain ⟨j, ne, nz⟩ := h
    have diff : b ≠ Finsupp.single i b.degree := fun eq => nz (by
      simpa [Finsupp.single_eq_of_ne ne] using DFunLike.congr_fun eq j)
    rw [if_neg diff]
    exact prod_eq_zero (mem_univ j) (by simp [axis, ne, nz])

theorem Curve.DirectionalJet.lower_axis {C : Curve d K} {p : Point d K} {a : ℕ} {i : Fin d}
    (D : C.DirectionalJet p (axis i) a) :
    D.operator - Kakeya.hasse (Finsupp.single i a) ∈ lower d K a := by
  classical
  let s := Finsupp.single i a
  let B := Kakeya.boundedExponents d a
  have smem : s ∈ B := by simp [B,s]
  have unit : D.weight s = 1 := by
    rw [D.leading _ (by simp [s]), axis_symbol, if_pos (by simp [s])]
  have split := Finset.add_sum_erase B (fun b => D.weight b • (Kakeya.hasse b : Module.End K (Ambient d K))) smem
  change (∑ b ∈ B, D.weight b • Kakeya.hasse b) - Kakeya.hasse s ∈ _
  rw [← split, unit, one_smul, add_sub_cancel_left]
  apply (lower d K a).sum_mem
  intro b hb
  obtain ⟨ne, mem⟩ := mem_erase.mp hb
  have bound := Kakeya.mem_boundedExponents.mp mem
  by_cases eq : b.degree = a
  · have zero : D.weight b = 0 := by rw [D.leading _ eq, axis_symbol, eq, if_neg ne]
    simp [zero]
  · cases a with
    | zero => omega
    | succ a => exact (operators d K a).smul_mem _ (hasse_mem (by omega))

theorem product_lower {ι : Type*} (D E : ι → Module.End K (Ambient d K)) (r : ι → ℕ)
    (orderD : ∀ i, D i ∈ operators d K (r i)) (orderE : ∀ i, E i ∈ operators d K (r i))
    (diff : ∀ i, D i - E i ∈ lower d K (r i)) (I : List ι) :
    (I.map D).prod - (I.map E).prod ∈ lower d K (I.map r).sum := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have eq : D i * (I.map D).prod - E i * (I.map E).prod =
        (D i - E i) * (I.map D).prod + E i * ((I.map D).prod - (I.map E).prod) := by
      simp only [sub_mul, mul_sub]; abel
    rw [eq]
    exact (lower ..).add_mem (lower_mul (diff i) (product_order D r orderD I)) (mul_lower (orderE i) ih)

theorem eval_lower_zero {D : Module.End K (Ambient d K)} {n : ℕ} (hd : D ∈ lower d K n)
    {p : Point d K} {f : Ambient d K} (vanishes : Kakeya.Vanishes n p f) : eval p (D f) = 0 := by
  cases n with
  | zero =>
    have eq : D = 0 := by simpa [lower] using hd
    simp [eq]
  | succ n =>
    change D ∈ operators d K n at hd
    induction hd using Submodule.span_induction with
    | mem x hx => obtain ⟨b, le, rfl⟩ := hx; exact vanishes b (by omega)
    | zero => simp
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul c _ _ hx => simp [smul_eval, hx]

end
end TightJoints.Curves
