import Nikodym.Paley
import Mathlib.Algebra.Field.ZMod

/-! The integer square-difference-free construction described in §3.1. -/

namespace Nikodym

variable {q : ℕ} [Fact q.Prime]

/-- The integer lifts of the two coordinates lie in the intervals of radius √q/10 and q/10. -/
def intPaleyPoints (q : ℕ) (I : Set ℤ) : Set (Point (ZMod q) 2) :=
  {p | ∃ x y : ℤ, (x : ZMod q) = p 0 ∧ (y : ZMod q) = p 1 ∧
    |(x:ℝ)| ≤ Real.sqrt q/10 ∧ |(y:ℝ)| ≤ (q:ℝ)/10 ∧ 2*y-x^2 ∈ I}

private theorem lift_small_int (z : ℤ) (red : (z:ZMod q) = 0) (small : |(z:ℝ)| < q) : z = 0 := by
  by_contra ne
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp red
  have abs := Int.natAbs_le_of_dvd_ne_zero dv ne
  have cast : (q:ℤ) ≤ |z| := by simpa using Int.ofNat_le.mpr abs
  exact small.not_ge (by exact_mod_cast cast)

theorem intPaley_matching (I : Set ℤ) (free : SquareDifferenceFree I) :
    IsInducedMatching (intPaleyPoints q I) := by
  let P := intPaleyPoints q I
  choose x y rx ry xb yb good using fun p : P ↦ p.property
  apply matching_of_slopes P (fun p _ ↦ p.val 0)
  intro p p' hit
  have eq : p'.val 1-p.val 1 = p.val 0*(p'.val 0-p.val 0) := hit 0
  have lift : y p'-y p-x p*(x p'-x p) = 0 := by
    apply lift_small_int (q:=q)
    · simp [rx,ry,eq]
    · push_cast
      have xd := (abs_sub _ _).trans (add_le_add (xb p') (xb p))
      have yd := (abs_sub _ _).trans (add_le_add (yb p') (yb p))
      have prod := mul_le_mul (xb p) xd (abs_nonneg _) (by positivity)
      have rhs : (Real.sqrt q/10)*(Real.sqrt q/10+Real.sqrt q/10) = (q:ℝ)/50 := by
        conv_rhs => rw [← Real.sq_sqrt (Nat.cast_nonneg q)]
        ring
      rw [rhs] at prod
      apply (abs_sub _ _).trans_lt
      rw [abs_mul]
      have qp : (0:ℝ) < q := by exact_mod_cast (Fact.out (p:=q.Prime)).pos
      linarith only [yd,prod,qp]
  have diff : (2*y p-(x p)^2)-(2*y p'-(x p')^2)=(x p-x p')^2 := by
    linear_combination -2*lift
  have same := free _ (good p) _ (good p') ⟨x p-x p', by rw [diff,pow_two]⟩
  rw [same,sub_self] at diff
  have first : x p' = x p := (sub_eq_zero.mp ((pow_eq_zero_iff (n:=2) (by decide)).mp diff.symm)).symm
  have second : y p' = y p := by simpa only [first,sub_self,mul_zero,sub_zero,sub_eq_zero] using lift
  apply Subtype.ext
  funext i
  fin_cases i
  · exact (rx p').symm.trans ((congrArg (fun z : ℤ ↦ (z:ZMod q)) first).trans (rx p))
  · exact (ry p').symm.trans ((congrArg (fun z : ℤ ↦ (z:ZMod q)) second).trans (ry p))


/-- An explicit lower count for every admissible square-difference-free interval set:
each tag has at least ⌊√q/20⌋ choices of x of the appropriate parity. -/
theorem intPaley_ncard_ge (I : Set ℤ)
    (interval : ∀ c ∈ I, 1 ≤ c ∧ (c:ℝ) ≤ (q:ℝ)/10) :
    ⌊Real.sqrt q/20⌋₊ * I.ncard ≤ (intPaleyPoints q I).ncard := by
  let N := ⌊Real.sqrt q/20⌋₊
  let r (c : ℤ) := c%2
  let x (a : Fin N × I) : ℤ := 2*(a.1.val:ℤ)+r a.2.val
  let y (a : Fin N × I) : ℤ := a.2.val/2+2*(a.1.val:ℤ)^2+2*(a.1.val:ℤ)*r a.2.val+r a.2.val
  have par (c : ℤ) : 0 ≤ r c ∧ r c ≤ 1 := by dsimp [r]; omega
  have tag (a : Fin N × I) : 2*y a-(x a)^2 = a.2.val := by
    have parity := par a.2.val
    have square : r a.2.val ^ 2 = r a.2.val := by
      rcases (show r a.2.val=0 ∨ r a.2.val=1 by omega) with h|h <;> simp [h]
    have hc : 2*(a.2.val/2)+r a.2.val = a.2.val := Int.mul_ediv_add_emod _ _
    dsimp only [x,y]
    linarith only [hc,square]
  have xpos (a : Fin N × I) : 0 ≤ x a := by dsimp [x]; linarith [(par a.2.val).1, Int.natCast_nonneg a.1.val]
  have xbound (a : Fin N × I) : |(x a:ℝ)| ≤ Real.sqrt q / 10 := by
    have bound : x a ≤ 2*(N:ℤ) := by
      have t := a.1.isLt
      have v := par a.2.val
      dsimp [x]
      omega
    have bn : (N:ℝ) ≤ Real.sqrt q/20 := Nat.floor_le (by positivity)
    have bx : (x a:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast bound
    rw [abs_of_nonneg (by exact_mod_cast xpos a)]
    linarith
  have ybound (a : Fin N × I) : |(y a:ℝ)| ≤ (q:ℝ)/10 := by
    have sq := pow_le_pow_left₀ (abs_nonneg _) (xbound a) 2
    rw [sq_abs,div_pow,Real.sq_sqrt (Nat.cast_nonneg q)] at sq
    have eq : 2*(y a:ℝ)-(x a:ℝ)^2=(a.2.val:ℝ) := by exact_mod_cast tag a
    have low : (1:ℝ) ≤ a.2.val := by exact_mod_cast (interval _ a.2.property).1
    rw [abs_of_nonneg (by linarith [sq_nonneg (x a:ℝ)])]
    linarith [Nat.cast_nonneg (α:=ℝ) q, (interval _ a.2.property).2]
  let point (a : Fin N × I) : intPaleyPoints q I :=
    ⟨Fin.cons (x a:ZMod q) (fun _ : Fin 1 ↦ (y a:ZMod q)),x a,y a,rfl,rfl,xbound a,ybound a,tag a ▸ a.2.property⟩
  have small_eq (a b : ℤ) (ha : |(a:ℝ)| ≤ (q:ℝ)/10) (hb : |(b:ℝ)| ≤ (q:ℝ)/10)
      (eq : (a:ZMod q) = (b:ZMod q)) : a = b := by
    apply sub_eq_zero.mp
    apply lift_small_int (q:=q)
    · simp [eq]
    · push_cast
      have h := (abs_sub (a:ℝ) b).trans (add_le_add ha hb)
      have qp : (0:ℝ) < q := by exact_mod_cast (Fact.out (p:=q.Prime)).pos
      linarith
  have sqrt_le : Real.sqrt (q:ℝ) ≤ q := by
    have q1 : (1:ℝ) ≤ q := by exact_mod_cast (Fact.out (p:=q.Prime)).one_le
    exact (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (sub_nonneg.mpr q1)])
  have injective : Function.Injective point := by
    intro a b eq
    have sx := small_eq (x a) (x b) (by linarith [xbound a]) (by linarith [xbound b])
      (congrArg (fun p : intPaleyPoints q I ↦ p.val 0) eq)
    have sy := small_eq (y a) (y b) (ybound a) (ybound b) (congrArg (fun p : intPaleyPoints q I ↦ p.val 1) eq)
    have sc : a.2.val = b.2.val := by rw [← tag a, ← tag b, sx, sy]
    refine Prod.ext (Fin.ext ?_) (Subtype.ext sc)
    dsimp only [x] at sx
    rw [sc] at sx
    omega
  have card := Nat.card_le_card_of_injective point injective
  simpa only [Nat.card_prod, Nat.card_fin] using card

theorem intPaley_IM_lower (I : Set ℤ) (free : SquareDifferenceFree I)
    (interval : ∀ c ∈ I, 1 ≤ c ∧ (c:ℝ) ≤ (q:ℝ)/10) :
    ⌊Real.sqrt q/20⌋₊ * I.ncard ≤ IM (ZMod q) 2 :=
  (intPaley_ncard_ge I interval).trans (card_le_IM _ (intPaley_matching I free))


/-- The preceding finite count gives the displayed square-root factor with an explicit constant. -/
theorem intPaley_sqrt_lower (I : Set ℤ) (free : SquareDifferenceFree I)
    (interval : ∀ c ∈ I, 1 ≤ c ∧ (c:ℝ) ≤ (q:ℝ)/10) (large : 400 ≤ q) :
    Real.sqrt q/40 * I.ncard ≤ (IM (ZMod q) 2:ℝ) := by
  have root : (20:ℝ) ≤ Real.sqrt q := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by
    norm_num
    exact_mod_cast large)
  have N1 : (1:ℝ) ≤ (⌊Real.sqrt q/20⌋₊:ℝ) := by
    exact_mod_cast (Nat.le_floor (by push_cast; linarith) : 1 ≤ ⌊Real.sqrt q/20⌋₊)
  have near := Nat.lt_floor_add_one (Real.sqrt q/20)
  exact (mul_le_mul_of_nonneg_right (by linarith : Real.sqrt q/40 ≤ (⌊Real.sqrt q/20⌋₊:ℝ))
    (Nat.cast_nonneg _)).trans (by exact_mod_cast intPaley_IM_lower I free interval)

/-- Quantitative implication of the integer construction when the cited large
square-difference-free set of exponent 3/4 is supplied. -/
theorem intPaley_five_quarters (I : Set ℤ) (free : SquareDifferenceFree I)
    (interval : ∀ c ∈ I, 1 ≤ c ∧ (c:ℝ) ≤ (q:ℝ)/10) (large : 400 ≤ q)
    (density : ((⌊(q:ℝ)/10⌋₊:ℕ):ℝ)^(3/(4:ℝ)) ≤ I.ncard) :
    (q:ℝ)^(5/(4:ℝ))/(40*(20:ℝ)^(3/(4:ℝ))) ≤ (IM (ZMod q) 2:ℝ) := by
  have q400 : (400:ℝ) ≤ q := by exact_mod_cast large
  have qpos : 0 < (q:ℝ) := by linarith
  have flo : (1:ℝ) ≤ (⌊(q:ℝ)/10⌋₊:ℝ) := by
    exact_mod_cast (Nat.le_floor (by push_cast; linarith) : 1 ≤ ⌊(q:ℝ)/10⌋₊)
  have d : ((q:ℝ)/20)^(3/(4:ℝ)) ≤ I.ncard := (Real.rpow_le_rpow (by positivity)
    (by linarith [Nat.lt_floor_add_one ((q:ℝ)/10)] : (q:ℝ)/20 ≤ (⌊(q:ℝ)/10⌋₊:ℝ)) (by norm_num)).trans density
  calc
    _ = Real.sqrt q/40 * ((q:ℝ)/20)^(3/(4:ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow qpos.le (by norm_num),
        show (5/(4:ℝ)) = 1/2+3/4 by norm_num, Real.rpow_add qpos]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left d (by positivity)).trans (intPaley_sqrt_lower I free interval large)

end Nikodym
