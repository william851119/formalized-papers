import SmallVC.LinkCounts
import SmallVC.ShadowPower
import Mathlib.Tactic.Linarith

namespace SmallVC
open Finset
open scoped Classical FinsetFamily
noncomputable section

def linkExponent (d : ℕ) : ℝ := (d : ℝ) / ((d-1 : ℕ) : ℝ)

def linkConstant (d M : ℕ) : ℝ :=
  (((d-1).factorial : ℝ) * (1+((d-1)*M : ℕ))) ^ linkExponent d

theorem linkConstant_pos (d M : ℕ) : 0 < linkConstant d M := by
  apply Real.rpow_pos_of_pos
  positivity

/-- Claim 3.4. Missing full-size witnesses leave little room for the shadow
of the complementary link. -/
theorem claim3_4 {n d M : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {F : Finset (Finset (Fin n))} {B : Finset (Fin n) → Finset (Fin n)}
    (uniform : Uniform F (d+1)) (missing : ∀ A ∈ F, Missing F A (B A))
    (fib : ∀ W, (F.filter (fun A => B A=W)).card ≤ M) (v : Fin n) :
    ((linkY F B v).card : ℝ) ≤ linkConstant d M *
      ((((n-1).choose (d-1) - (linkX F B v).card : ℕ) : ℝ)^linkExponent d +
      (n : ℝ)^(((d-2 : ℕ) : ℝ)*linkExponent d)) := by
  let x := (n-1).choose (d-1) - (linkX F B v).card
  let y := n^(d-2)
  let a := ((d-1).factorial : ℝ)
  let L := (d-1)*M
  let t := max (x : ℝ) (y : ℝ)
  let Y := linkY F B v
  have le := shadow_plus_linkX hn hd uniform missing fib v
  have ps : (∂ Y).card ≤ x+L*y := by
    dsimp [Y,x,L,y]
    rw [Nat.mul_right_comm] at le
    omega
  have power := shadow_power hd (uniform_linkY (B := B) uniform v)
  have p : 0 ≤ linkExponent d := by unfold linkExponent; positivity
  have xpos : (0:ℝ) ≤ x := by positivity
  have ypos : (0:ℝ) ≤ y := by positivity
  have apos : 0 ≤ a := by dsimp [a]; positivity
  have cpos : 0 ≤ a * (1+(L:ℝ)) := mul_nonneg apos (by positivity)
  have mpos : 0 ≤ t := xpos.trans (le_max_left ..)
  have major : (a * (∂ Y).card) ≤ (a * (1+(L:ℝ))) * t := by
    calc
      _ ≤ a*((x : ℝ)+(L:ℝ)*y) := mul_le_mul_of_nonneg_left (by exact_mod_cast ps) apos
      _ ≤ a*(t+(L:ℝ)*t) := mul_le_mul_of_nonneg_left
        (add_le_add (le_max_left ..) (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _))) apos
      _ = _ := by ring
  have split : t^linkExponent d ≤ (x:ℝ)^linkExponent d + (y:ℝ)^linkExponent d := by
    rcases le_total (x:ℝ) y with h|h
    · rw [show t=(y:ℝ) from max_eq_right h]
      linarith [Real.rpow_nonneg xpos (linkExponent d)]
    · rw [show t=(x:ℝ) from max_eq_left h]
      linarith [Real.rpow_nonneg ypos (linkExponent d)]
  have yp : (y:ℝ)^linkExponent d = (n:ℝ)^(((d-2 : ℕ) : ℝ)*linkExponent d) := by
    simp only [y,Nat.cast_pow,Real.rpow_mul (Nat.cast_nonneg n),Real.rpow_natCast]
  calc
    (Y.card : ℝ) ≤ (a*(∂ Y).card)^linkExponent d := power
    _ ≤ ((a*(1+(L:ℝ)))*t)^linkExponent d := Real.rpow_le_rpow (by positivity) major p
    _ = linkConstant d M * t^linkExponent d := Real.mul_rpow cpos mpos
    _ ≤ _ := by rw [← yp]; exact mul_le_mul_of_nonneg_left split (linkConstant_pos ..).le

end
end SmallVC
