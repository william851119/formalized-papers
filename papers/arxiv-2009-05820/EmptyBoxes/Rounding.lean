import EmptyBoxes.Period

namespace EmptyBoxes
open Finset

/-- The common scale is `n/(2γ^11)`. Offsets and steps below are expressed
in units of this scale throughout the deterministic preprocessing. -/
def budget (g s : ℕ) := 2*s*g^11

def roundedA (g s A : ℕ) := 2*g^7*(A/(2*s*g^7))
def roundedD (s D : ℕ) := 2*(D/(2*s))

theorem roundA_bounds {g s : ℕ} (hg : 0<g) (hs : 0<s) (A : ℕ) :
    s*roundedA g s A≤A ∧ A<s*roundedA g s A+2*s*g^7 := by
  have h : 0<2*s*g^7 := by positivity
  have m := Nat.mod_lt A h
  have e := Nat.div_add_mod A (2*s*g^7)
  have eq : s*roundedA g s A=(2*s*g^7)*(A/(2*s*g^7)) := by unfold roundedA; ring
  rw [eq]
  omega

theorem roundD_bounds {s : ℕ} (hs : 0<s) (D : ℕ) :
    s*roundedD s D≤D ∧ D<s*roundedD s D+2*s := by
  have h : 0<2*s := by omega
  have m := Nat.mod_lt D h
  have e := Nat.div_add_mod D (2*s)
  have eq : s*roundedD s D=(2*s)*(D/(2*s)) := by unfold roundedD; ring
  rw [eq]
  omega

theorem roundedD_lower {g s D : ℕ} (hs : 0<s) (hD : 2*s*g^8≤D) : 2*g^8≤roundedD s D := by
  have h : g^8≤D/(2*s) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hD)
  unfold roundedD
  omega

/-- Claim 3. The multiplier k is a nonnegative index of the CRT progression. -/
theorem claim3 {g s A D x k : ℕ} (hg : 6≤g) (hs : 0<s) (hD : 2*s*g^8≤D)
    (hx : x<budget g s*g^4)
    (hits : x≤s*roundedA g s A+k*(s*roundedD s D) ∧
      s*roundedA g s A+k*(s*roundedD s D)<x+s*g^8) :
    x≤A+k*D ∧ A+k*D<x+2*s*g^8 := by
  have a := roundA_bounds (by omega : 0<g) hs A
  have b := roundD_bounds hs D
  have d := roundedD_lower hs hD
  have hk : k≤2*g^7 := by
    by_contra! gt
    have low : (2*g^7+1)*(s*g^8) ≤ k*(s*roundedD s D) := by gcongr <;> omega
    have eq : (2*g^7+1)*(s*g^8)=budget g s*g^4+s*g^8 := by unfold budget; ring
    rw [eq] at low
    omega
  have err : A+k*D < (s*roundedA g s A+k*(s*roundedD s D)) + 2*s*g^7+k*(2*s) := by
    have h := Nat.mul_le_mul_left k b.2.le
    rw [Nat.mul_add] at h
    omega
  have margin : 2*s*g^7+k*(2*s) ≤ s*g^8 := by
    calc _ ≤ 2*s*g^7+(2*g^7)*(2*s) := by gcongr
         _ = 6*(s*g^7) := by ring
         _ ≤ g*(s*g^7) := by gcongr
         _ = s*g^8 := by ring
  constructor
  · exact hits.1.trans (Nat.add_le_add a.1 (Nat.mul_le_mul_left k b.1))
  · have eq : 2*s*g^8=s*g^8+s*g^8 := by ring
    omega

namespace GoodPair
variable {d n : ℕ} {p : Fin d → ℕ} (G : GoodPair p n)

theorem widths_le : G.widths≤(∏ i,p i)^3 := by
  rw [widths,←Finset.prod_pow]
  apply prod_le_prod' (fun i _ => (Nat.sub_le _ _).trans (G.top i))

theorem volume_bounds (hp : ∀ i, 0<p i) (hn : 0<n) :
    G.step*(∏ i,p i)^3 ≤ 4*n*G.widths ∧ n*G.widths ≤ G.step*(∏ i,p i)^3 := by
  have s := G.step_pos hp
  have g : 0<∏ i,p i := Finset.prod_pos (fun i _ => hp i)
  have lo := G.lower
  have hi := G.upper
  rw [G.volume_ratio,←Nat.cast_prod] at lo hi
  have Hn : (0:ℝ)<n := by exact_mod_cast hn
  have Hs : (0:ℝ)<G.step := by exact_mod_cast s
  have Hg : (0:ℝ)<(∏ i,p i:ℕ) := by exact_mod_cast g
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at lo
  rw [div_le_div_iff₀ (by positivity) Hn] at hi
  constructor
  · exact_mod_cast (show (G.step:ℝ)*((∏ i,p i:ℕ):ℝ)^3≤4*n*G.widths by linarith)
  · exact_mod_cast (show (n:ℝ)*G.widths≤G.step*((∏ i,p i:ℕ):ℝ)^3 by linarith)

theorem step_upper (hp : ∀ i, 0<p i) (hn : 0<n) : G.step≤4*n := by
  have vb := (G.volume_bounds hp hn).1.trans (Nat.mul_le_mul_left (4*n) G.widths_le)
  exact Nat.le_of_mul_le_mul_right vb (pow_pos (Finset.prod_pos (fun i _ => hp i)) 3)

theorem step_lower {s : ℕ} (hp : ∀ i, 0<p i) (hs : 0<s) (hn : n=budget (∏ i,p i) s) :
    2*s*(∏ i,p i)^8 ≤ G.step := by
  let g := ∏ i,p i
  have hg : 0<g := Finset.prod_pos (fun i _ => hp i)
  have eq : n=(2*s*g^8)*g^3 := by rw [hn]; unfold budget g; ring
  have pos : 0<n := by rw [eq]; positivity
  have lo : n≤G.step*g^3 := (Nat.le_mul_of_pos_right n G.widths_pos).trans (G.volume_bounds hp pos).2
  exact Nat.le_of_mul_le_mul_right (eq.symm.le.trans lo) (pow_pos hg 3)

end GoodPair
end EmptyBoxes
