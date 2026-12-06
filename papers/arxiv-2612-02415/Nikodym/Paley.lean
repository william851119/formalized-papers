import Nikodym.ProductSize
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-! The square-difference-free construction and the square-field example in §3.1. -/

namespace Nikodym

variable {K F : Type*} [Field K] [Field F]

/-- Distinct elements have a nonsquare difference. -/
def SquareDifferenceFree {S : Type*} [Ring S] (I : Set S) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, IsSquare (a-b) → a = b

def paleyPoints (I : Set K) : Set (Point K 2) := {p | 2*p 1-(p 0)^2 ∈ I}

/-- The tangent line of slope x to the corresponding parabola hits only its assigned point. -/
theorem paley_matching (I : Set K) (free : SquareDifferenceFree I) : IsInducedMatching (paleyPoints I) := by
  apply matching_of_slopes (paleyPoints I) (fun p _ ↦ p.val 0)
  intro p x hit
  have eq : x.val 1 - p.val 1 = p.val 0*(x.val 0-p.val 0) := hit 0
  have diff : (2*p.val 1-(p.val 0)^2) - (2*x.val 1-(x.val 0)^2) = (p.val 0-x.val 0)^2 := by
    linear_combination -2*eq
  have same := free _ p.property _ x.property ⟨p.val 0-x.val 0, by rw [diff, pow_two]⟩
  rw [same, sub_self] at diff
  have first : x.val 0 = p.val 0 := by
    have z := pow_eq_zero_iff (n:=2) (by decide) |>.mp diff.symm
    exact (sub_eq_zero.mp z).symm
  apply Subtype.ext
  funext i
  fin_cases i
  · exact first
  · simpa [first] using sub_eq_zero.mp (by simpa [first] using eq : x.val 1-p.val 1 = 0)

private noncomputable def paleyEquiv (I : Set K) (two : (2:K) ≠ 0) : K × I ≃ paleyPoints I where
  toFun xy := ⟨Fin.cons xy.1 (fun _ : Fin 1 ↦ (xy.2.val+xy.1^2)/2), by
    change 2*((xy.2.val+xy.1^2)/2)-xy.1^2 ∈ I
    rw [show 2*((xy.2.val+xy.1^2)/2)-xy.1^2 = xy.2.val by field_simp; ring]
    exact xy.2.property⟩
  invFun p := (p.val 0, ⟨2*p.val 1-(p.val 0)^2,p.property⟩)
  left_inv xy := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change 2*((xy.2.val+xy.1^2)/2)-xy.1^2=xy.2.val
    field_simp
    ring
  right_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · change (2*p.val 1-(p.val 0)^2+(p.val 0)^2)/2=p.val 1
      field_simp
      ring

theorem paley_ncard [Fintype K] (I : Set K) (two : (2:K) ≠ 0) :
    (paleyPoints I).ncard = Fintype.card K * I.ncard := by
  change Nat.card _ = _
  rw [Nat.card_congr (paleyEquiv I two).symm, Nat.card_prod, Nat.card_eq_fintype_card (α:=K)]
  rfl

theorem paley_IM_lower [Fintype K] (I : Set K) (free : SquareDifferenceFree I) (two : (2:K) ≠ 0) :
    Fintype.card K * I.ncard ≤ IM K 2 := by
  rw [← paley_ncard I two]
  exact card_le_IM _ (paley_matching I free)

variable [Fintype F] [Fintype K] [Algebra F K]

/-- If the ambient finite field has the square of the subfield's order, every subfield element
is a square in the ambient field. -/
theorem isSquare_subfield (odd : Odd (Fintype.card F)) (card : Fintype.card K = Fintype.card F ^ 2)
    (x : F) : IsSquare (algebraMap F K x) := by
  by_cases h : x = 0
  · simp [h]
  have char : ringChar K ≠ 2 := by
    intro hh
    have parity := FiniteField.even_card_of_char_two hh
    rw [card] at parity
    have := Nat.odd_iff.mp (odd.pow (n:=2))
    omega
  apply (FiniteField.isSquare_iff char ((map_ne_zero _).mpr h)).mpr
  obtain ⟨m,hm⟩ := odd
  have expo : Fintype.card K / 2 = (Fintype.card F - 1)*(m+1) := by
    rw [card,hm]
    have a : (2*m+1)^2 = 2*((2*m)*(m+1))+1 := by ring
    rw [a, show 2*m+1-1 = 2*m by omega]
    omega
  rw [expo, pow_mul, ← map_pow, FiniteField.pow_card_sub_one_eq_one x h, map_one, one_pow]

/-- A nonsquare scalar multiple of the subfield is square-difference-free and has full
subfield cardinality. -/
theorem scaled_subfield_free (odd : Odd (Fintype.card F)) (card : Fintype.card K = Fintype.card F ^ 2)
    (c : K) (nonSquare : ¬ IsSquare c) :
    SquareDifferenceFree (Set.range (fun x : F ↦ c * algebraMap F K x)) ∧
      (Set.range (fun x : F ↦ c * algebraMap F K x)).ncard = Fintype.card F := by
  have nc : c ≠ 0 := fun h ↦ nonSquare (h ▸ IsSquare.zero)
  constructor
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hs
    by_contra hn
    have xy : x ≠ y := fun h ↦ hn (h ▸ rfl)
    have nz : algebraMap F K (x-y) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr xy)
    rw [← mul_sub, ← map_sub] at hs
    have := hs.div (isSquare_subfield odd card (x-y))
    exact nonSquare ((show c*algebraMap F K (x-y)/algebraMap F K (x-y) = c by field_simp) ▸ this)
  · have inj : Function.Injective (fun x : F ↦ c * algebraMap F K x) :=
      fun _ _ h ↦ (algebraMap F K).injective (mul_left_cancel₀ nc h)
    simpa only [Set.ncard_eq_toFinset_card', Fintype.card_coe] using
      (show Nat.card (Set.range fun x : F ↦ c * algebraMap F K x) = Fintype.card F by
        rw [Nat.card_congr (Equiv.ofInjective _ inj).symm, Nat.card_eq_fintype_card])

/-- The resulting square-field matching meets the q^(3/2) lower bound. -/
theorem paley_square_field_lower (odd : Odd (Fintype.card F)) (card : Fintype.card K = Fintype.card F ^ 2) :
    (Fintype.card K:ℝ)^(3/(2:ℝ)) ≤ (IM K 2:ℝ) := by
  have char : ringChar K ≠ 2 := by
    intro hh
    have h := FiniteField.even_card_of_char_two hh
    rw [card] at h
    have := Nat.odd_iff.mp (odd.pow (n:=2))
    omega
  obtain ⟨c,hn⟩ := FiniteField.exists_nonsquare char
  obtain ⟨free,count⟩ := scaled_subfield_free odd card c hn
  have two : (2:K) ≠ 0 := Ring.two_ne_zero char
  have matchSize := paley_IM_lower _ free two
  rw [count,card] at matchSize
  rw [card,Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _), show ((2:ℕ):ℝ)*(3/2) = 3 by norm_num,
    show (3:ℝ)=((3:ℕ):ℝ) by rfl, Real.rpow_natCast]
  exact_mod_cast (show Fintype.card F ^ 3 ≤ IM K 2 by simpa [pow_succ] using matchSize)

end Nikodym
