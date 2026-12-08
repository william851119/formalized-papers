import ColorfulKK.CompleteRainbow

namespace ColorfulKK
open Finset Real
noncomputable section

def normalizedRainbow {V : Type*} [Fintype V] {r : ℕ} (G : Graph V r) (d : ℕ) : ℝ :=
  (d.factorial:ℝ) * (G.rainbowCliques d).card / (2*(G.cliques 2).card)^(d/2)

def cayleyFourRatio (r : ℝ) := (r-1)*(r-3)/(r*(r+1))
def cayleySixRatio (r : ℝ) := (r-1)*(r-3)*(r-7)*(r-14)/(r^2*(r+1)^2)
def completeSixRatio (n : ℝ) := (n-2)*(n-3)*(n-4)*(n-5)/(n^2*(n-1)^2)

theorem cayley_ratios (k : ℕ) (hk : 4≤k) :
    normalizedRainbow (Cayley.graph k) 4 = cayleyFourRatio ((2:ℝ)^k-1) ∧
    normalizedRainbow (Cayley.graph k) 6 = cayleySixRatio ((2:ℝ)^k-1) := by
  let n : ℕ := 2^k
  have hn : 16 ≤ n := Nat.pow_le_pow_right (by decide : 0<2) hk
  have lift (a : ℕ) (h : a≤16) : ((n-a:ℕ):ℝ)=(n:ℝ)-a := Nat.cast_sub (h.trans hn)
  have pos : (15:ℝ)<n := by exact_mod_cast (by omega : 15<n)
  obtain ⟨e,f,s⟩ := Cayley.graph_counts k
  change _ = n*(n-1) at e
  change _ = n*(n-1)*(n-2)*(n-4) at f
  change _ = n*(n-1)*(n-2)*(n-4)*(n-8)*(n-15) at s
  replace e := congrArg (Nat.cast : ℕ → ℝ) e
  replace f := congrArg (Nat.cast : ℕ → ℝ) f
  replace s := congrArg (Nat.cast : ℕ → ℝ) s
  simp only [Nat.cast_mul,Nat.cast_ofNat,lift 1 (by decide),lift 2 (by decide),lift 4 (by decide),
    lift 8 (by decide),lift 15 (by decide)] at e f s
  have power : (2:ℝ)^k=(n:ℝ) := by simp [n]
  unfold normalizedRainbow cayleyFourRatio cayleySixRatio
  rw [power]
  constructor
  · change 24*_/(2*_)^2=_
    rw [e,f]
    field_simp [show (n:ℝ)≠0 by linarith,show (n:ℝ)-1≠0 by linarith]
    ring
  · change 720*_/(2*_)^3=_
    rw [e,s]
    field_simp [show (n:ℝ)≠0 by linarith,show (n:ℝ)-1≠0 by linarith]
    ring

theorem complete_six_ratio (n : ℕ) (hn : 6≤n) :
    normalizedRainbow (CompleteRainbow.graph n) 6 = completeSixRatio n := by
  obtain ⟨e,t⟩ := CompleteRainbow.rainbow_counts n 6
  have count := Nat.descFactorial_eq_factorial_mul_choose n 6
  norm_num [Nat.descFactorial] at count
  have cast (a : ℕ) (h : a≤6) : ((n-a:ℕ):ℝ)=(n:ℝ)-a := Nat.cast_sub (h.trans hn)
  have c : (5:ℝ)<n := by exact_mod_cast (by omega : 5<n)
  replace e := congrArg (Nat.cast : ℕ → ℝ) e
  replace count := congrArg (Nat.cast : ℕ → ℝ) count
  simp only [Nat.cast_mul,Nat.cast_ofNat,cast 1 (by decide),cast 2 (by decide),cast 3 (by decide),
    cast 4 (by decide),cast 5 (by decide)] at e count
  unfold normalizedRainbow completeSixRatio
  change 720*_/(2*_)^3=_
  rw [t,e,←count]
  field_simp [show (n:ℝ)≠0 by linarith,show (n:ℝ)-1≠0 by linarith]
  ring

end
end ColorfulKK
