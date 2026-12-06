import Spread.LatticeLimits

namespace Spread
open Filter Kakeya
open scoped Topology
noncomputable section

private theorem id_scale :
    Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [show (n:ℝ)≠0 by exact_mod_cast (by omega : n≠0)]

private def degreeMass (s n : ℕ) : ℕ := ∑ i ∈ boundedExponents s (n-1), i.degree

private theorem degreeMass_limit (s : ℕ) :
    Tendsto (fun n : ℕ => (degreeMass s n:ℝ)/(n:ℝ)^(s+1)) atTop
      (𝓝 (s/(s+1).factorial)) := by
  have a := choose_limit id id_scale s
  have b := choose_limit id id_scale (s+1)
  simp only [one_pow] at a b
  have t := a.sub b
  have eq : 1/(s.factorial:ℝ)-1/((s+1).factorial:ℝ) = s/(s+1).factorial := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [eq] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := degree_sum_identity s (n-1)
  rw [show n-1+s+1=n+s by omega,show n-1+s=n+s-1 by omega,show n-1+1=n by omega] at h
  change degreeMass s n + _ = _ at h
  have e := congrArg (fun z : ℕ => (z:ℝ)) h
  push_cast at e
  have np : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  simp only [id_eq,show n+(s+1)-1=n+s by omega,pow_succ]
  field_simp
  nlinarith only [e]

theorem sloping_fiber_limit (s γ : ℕ) (hγ : 0<γ) :
    Tendsto (fun n : ℕ => ((Kakeya.highIndices s γ n n).card:ℝ)/(n:ℝ)^(s+1)) atTop
      (𝓝 ((1-1/(γ:ℝ))*s/(s+1).factorial)) := by
  let c := 1-1/(γ:ℝ)
  let L (n : ℕ) := c * ((degreeMass s n:ℝ)/(n:ℝ)^(s+1))
  let E (n : ℕ) := (((n+s-1).choose s:ℕ):ℝ)/(n:ℝ)^(s+1)
  have hL : Tendsto L atTop (𝓝 (c*s/(s+1).factorial)) := by
    simpa [L,mul_div_assoc] using (degreeMass_limit s).const_mul c
  have hU : Tendsto (fun n => L n+E n) atTop (𝓝 (c*s/(s+1).factorial)) := by
    simpa using hL.add (horizontal_remainder_limit s)
  have bound : ∀ᶠ n in atTop, L n ≤ ((Kakeya.highIndices s γ n n).card:ℝ)/(n:ℝ)^(s+1) ∧
      ((Kakeya.highIndices s γ n n).card:ℝ)/(n:ℝ)^(s+1) ≤ L n + E n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨lo,hi⟩ := high_index_bounds s γ n n hγ hn le_rfl
    change (γ-1)*degreeMass s n ≤ _ at lo
    change _ ≤ (γ-1)*degreeMass s n+_ at hi
    have lo' := (Nat.cast_le (α:=ℝ)).mpr lo
    have hi' := (Nat.cast_le (α:=ℝ)).mpr hi
    push_cast [Nat.cast_sub (by omega : 1≤γ)] at lo' hi'
    have gp : (0:ℝ)<γ := by exact_mod_cast hγ
    have np : (0:ℝ)<n := by exact_mod_cast hn
    have ge : (γ:ℝ)*c=γ-1 := by dsimp [c]; field_simp
    change c*((_:ℝ)/_) ≤ _ ∧ _ ≤ c*((_:ℝ)/_) + _
    dsimp [E]
    rw [←mul_div_assoc, ←add_div]
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply le_of_mul_le_mul_left (a:=(γ:ℝ)) _ gp
      rwa [←mul_assoc,ge]
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply le_of_mul_le_mul_left (a:=(γ:ℝ)) _ gp
      rwa [mul_add,←mul_assoc,ge]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU (bound.mono fun _ h => h.1)
    (bound.mono fun _ h => h.2)

def highVolume (s γ : ℕ) (u c : ℝ) :=
  (c-u)/s.factorial + (1-1/(γ:ℝ))*s/(s+1).factorial

theorem high_lattice_limit (s γ : ℕ) (hγ : 0<γ) {u c : ℝ} (hu : 1≤u) (huc : u≤c) :
    Tendsto (fun n : ℕ =>
      ((Spread.highIndices s γ n (threshold u n) (threshold c n)).card:ℝ)/(n:ℝ)^(s+1))
      atTop (𝓝 (highVolume s γ u c)) := by
  have hU := threshold_limit (show 0≤u by linarith)
  have hC := threshold_limit (show 0≤c by linarith)
  have a := (hC.sub hU).mul (choose_limit id id_scale s)
  have t := a.add (sloping_fiber_limit s γ hγ)
  simp only [one_pow,mul_one_div] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have nu : n ≤ threshold u n := by
    change n≤⌈u*(n:ℝ)⌉₊
    calc
      n = ⌈(n:ℝ)⌉₊ := by simp
      _ ≤ _ := Nat.ceil_mono (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  have uc : threshold u n ≤ threshold c n := Nat.ceil_mono (mul_le_mul_of_nonneg_right huc (Nat.cast_nonneg _))
  rw [high_count_exact hn nu uc,Nat.cast_add,Nat.cast_mul,Nat.cast_sub uc]
  simp only [id_eq,pow_succ]
  ring

/-- Explicit finite upper bound for the local codimension, divided by n^d. -/
def localCount (s γ m : ℕ) (u c : ℝ) (n : ℕ) : ℕ :=
  (threshold u n+s).choose (s+1) + m*(Spread.highIndices s γ n (threshold u n) (threshold c n)).card

def localVolume (s γ m : ℕ) (u c : ℝ) : ℝ :=
  u^(s+1)/(s+1).factorial + m*highVolume s γ u c

theorem local_count_limit (s γ m : ℕ) (hγ : 0<γ) {u c : ℝ} (hu : 1≤u) (huc : u≤c) :
    Tendsto (fun n : ℕ => (localCount s γ m u c n:ℝ)/(n:ℝ)^(s+1)) atTop
      (𝓝 (localVolume s γ m u c)) := by
  have low := choose_limit (threshold u) (threshold_limit (show 0≤u by linarith)) (s+1)
  have h := low.add ((high_lattice_limit s γ hγ hu huc).const_mul (m:ℝ))
  apply h.congr (fun n => by
    simp only [localCount, Nat.cast_add, Nat.cast_mul,show threshold u n+(s+1)-1=threshold u n+s by omega]
    ring)

end
end Spread
