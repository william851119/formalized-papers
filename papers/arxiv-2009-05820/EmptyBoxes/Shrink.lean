import EmptyBoxes.GoodBoxes
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace EmptyBoxes
noncomputable section
open scoped Classical

/-- A bad coordinate meets the level k+1 grid despite having length
less than twice the level k+2 mesh. -/
def BadInterval (p : ℕ) (s u : ℝ) : Prop :=
  ∃ k a : ℕ, s≤(a:ℝ)/(p:ℝ)^(k+1) ∧ (a:ℝ)/(p:ℝ)^(k+1)<u ∧ u-s<2/(p:ℝ)^(k+2)

/-- Endpoints on the mesh of the smallest level t with p⁻ᵗ ≤ u-s,
followed by one more subdivision. -/
structure ShrunkInterval (p : ℕ) (s u : ℝ) where
  t : ℕ
  a : ℕ
  b : ℕ
  span : a<b
  top : b<p^(t+1)
  narrow : b-a<p^2
  left : s<(a:ℝ)/(p:ℝ)^(t+1)
  right : (b:ℝ)/(p:ℝ)^(t+1)<u
  fraction : (1-2/(p:ℝ))*(u-s)≤((b:ℝ)-a)/(p:ℝ)^(t+1)
  scale : (u-s)*(p:ℝ)^t<(p:ℝ)

/-- Rounding inwards at both endpoints also makes the
resulting half-open interval lie inside the original open interval. -/
theorem shrink_next_mesh {p : ℕ} (hp : 3≤p) {s u : ℝ} (s0 : 0≤s) (su : s<u) (u1 : u≤1) :
    Nonempty (ShrunkInterval p s u) := by
  let w := u-s
  have wp : 0<w := sub_pos.mpr su
  have pr : (3:ℝ)≤p := by exact_mod_cast hp
  have pp : (0:ℝ)<p := by linarith
  have ex : ∃ t : ℕ, 1≤w*(p:ℝ)^t := by
    obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (1/w) (by linarith : (1:ℝ)<p)
    exact ⟨t,by linarith [(div_lt_iff₀ wp).mp ht]⟩
  let t := Nat.find ex
  have enough : 1≤w*(p:ℝ)^t := Nat.find_spec ex
  have small : w*(p:ℝ)^t<p := by
    rcases ht : t with _|v
    · simp [w]; linarith
    · have prev : ¬1≤w*(p:ℝ)^v := Nat.find_min ex (show v<t by omega)
      rw [pow_succ]
      nlinarith only [mul_lt_mul_of_pos_right (lt_of_not_ge prev) pp]
  let D : ℝ := (p:ℝ)^(t+1)
  have dp : 0<D := pow_pos pp _
  have dpow : D=(p:ℝ)^t*p := pow_succ _ _
  have meshLo : (p:ℝ)≤w*D := by
    rw [dpow]; nlinarith only [mul_le_mul_of_nonneg_right enough pp.le]
  have meshHi : w*D<(p:ℝ)^2 := by
    rw [dpow]; nlinarith only [mul_lt_mul_of_pos_right small pp]
  let a := ⌊s*D⌋₊+1
  let b := ⌈u*D⌉₊-1
  have up : 0<u*D := mul_pos (s0.trans_lt su) dp
  have ceilPos : 0<⌈u*D⌉₊ := Nat.ceil_pos.mpr up
  have aLo : s*D<a := by simpa [a] using Nat.lt_floor_add_one (s*D)
  have aHi : (a:ℝ)≤s*D+1 := by simpa [a] using Nat.floor_le (mul_nonneg s0 dp.le)
  have bLo : u*D-1≤b := by
    dsimp [b]; rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith [Nat.le_ceil (u*D)]
  have bHi : (b:ℝ)<u*D := by
    dsimp [b]; rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith [Nat.ceil_lt_add_one up.le]
  have span : a<b := by exact_mod_cast (show (a:ℝ)<b by dsimp [w] at meshLo; nlinarith)
  have top : b<p^(t+1) := by
    have h : (b:ℝ)<D := bHi.trans_le (by simpa using mul_le_mul_of_nonneg_right u1 dp.le)
    change (b:ℝ)<(p:ℝ)^(t+1) at h
    exact_mod_cast h
  refine ⟨⟨t,a,b,span,top,?_,(lt_div_iff₀ dp).mpr aLo,(div_lt_iff₀ dp).mpr bHi,?_,small⟩⟩
  · have h : (b:ℝ)-a<(p:ℝ)^2 := by dsimp [w] at meshHi; nlinarith
    exact_mod_cast (show ((b-a:ℕ):ℝ)<(p:ℝ)^2 by simpa [Nat.cast_sub span.le] using h)
  · apply (le_div_iff₀ dp).mpr
    have rat : 2≤(2/(p:ℝ))*(w*D) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left meshLo (by positivity : 0≤2/(p:ℝ)))
      field_simp
      norm_num
    dsimp [w] at rat
    nlinarith

/-- Claim 6. Every base p≥2 admits an interior p-interval of width at
least (1−2/p)(u−s) spanning fewer than p² grid cells. -/
theorem claim6 {p : ℕ} (hp : 2≤p) {s u : ℝ} (s0 : 0≤s) (su : s<u) (u1 : u≤1) :
    ∃ ℓ a b : ℕ, a<b ∧ b<p^ℓ ∧ b-a<p^2 ∧ s<(a:ℝ)/(p:ℝ)^ℓ ∧ (b:ℝ)/(p:ℝ)^ℓ<u ∧
      (1-2/(p:ℝ))*(u-s)≤((b:ℝ)-a)/(p:ℝ)^ℓ := by
  by_cases big : 3≤p
  · obtain ⟨g⟩ := shrink_next_mesh big s0 su u1
    exact ⟨g.t+1,g.a,g.b,g.span,g.top,g.narrow,g.left,g.right,g.fraction⟩
  · have eq : p=2 := by omega
    subst p
    have w := sub_pos.mpr su
    obtain ⟨ℓ,hℓ⟩ := pow_unbounded_of_one_lt (3/(u-s)) (by norm_num : (1:ℝ)<2)
    have wide := (div_lt_iff₀ w).mp hℓ
    let a := ⌊s*(2:ℝ)^ℓ⌋₊+1
    have dp : 0<(2:ℝ)^ℓ := by positivity
    have l : s*(2:ℝ)^ℓ<(a:ℝ) := by simpa [a] using Nat.lt_floor_add_one (s*2^ℓ)
    have h : (a:ℝ)+1<u*2^ℓ := by
      have f := Nat.floor_le (mul_nonneg s0 dp.le)
      dsimp [a]; push_cast; nlinarith only [f,wide]
    have top : a+1<2^ℓ := by
      have endpt := h.trans_le (mul_le_mul_of_nonneg_right u1 dp.le)
      rw [one_mul] at endpt
      exact_mod_cast endpt
    refine ⟨ℓ,a,a+1,by omega,top,by omega,?_,?_,?_⟩
    · exact (lt_div_iff₀ dp).mpr l
    · apply (div_lt_iff₀ dp).mpr
      simpa using h
    · push_cast
      norm_num

end
end EmptyBoxes
