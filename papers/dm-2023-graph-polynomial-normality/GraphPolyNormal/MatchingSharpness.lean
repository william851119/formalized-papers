import GraphPolyNormal.SplitAtom
import GraphPolyNormal.CountApplications
import Mathlib.Analysis.SpecificLimits.Basic

namespace GraphPolyNormal.Examples
open Filter Asymptotics Real
open scoped Topology Classical
noncomputable section

def longPart (r : ℝ) (n : ℕ) := ⌊r*n⌋₊

private theorem room {r : ℝ} (hr : 1<r) (n : ℕ) : n≤longPart r n :=
  Nat.le_floor (by nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (Nat.cast_nonneg (α:=ℝ) n)])

def densityAt (r : ℝ) (c : Bool) := (2*r+(if c then 1 else 0))/(2*(1+r)^2)

theorem matching_limits {r : ℝ} (hr : 1<r) (c : Bool) :
    Tendsto (fun n=>((splitGraph n (longPart r n) 0 c).edgeFinset.card:ℝ)/
      (Fintype.card (Vertices n (longPart r n) 0):ℝ)^2) atTop (𝓝 (densityAt r c)) ∧
    (fun n=>(Fintype.card (Vertices n (longPart r n) 0):ℝ)) =O[atTop]
      (fun n=>(matchingNumber (splitGraph n (longPart r n) 0 c):ℝ)) ∧
    ¬Normal (fun n=>matchingPolynomial (splitGraph n (longPart r n) 0 c)) := by
  have pos : 0<r := by linarith
  let B (n : ℕ) := (longPart r n:ℝ)/n
  have b : Tendsto B atTop (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop pos.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim : Tendsto (fun n : ℕ=>(1:ℝ)-1/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  have nz : 2*(1+r)^2≠0 := by positivity
  refine ⟨?_,?_,?_⟩
  · have adj : Tendsto (fun n : ℕ=> if c then (1:ℝ)-1/n else 0) atTop
        (𝓝 (if c then (1:ℝ) else 0)) := by cases c <;> first | exact lim | exact tendsto_const_nhds
    have h := ((b.const_mul 2).add adj).div (((tendsto_const_nhds.add b).pow 2).const_mul 2) nz
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have n0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    have nd : 0<(n:ℝ)+(longPart r n:ℝ) := by positivity
    rw [split_vertex_count]
    push_cast
    dsimp [B]
    have e := split_edges n (longPart r n) 0 c
    cases c <;> simp only [Bool.false_eq_true,if_false,if_true,add_zero] at *
    · have he : 2*((splitGraph n (longPart r n) 0 false).edgeFinset.card:ℝ)=2*n*(longPart r n) := by exact_mod_cast e
      field_simp
      nlinarith [he]
    · have he : 2*((splitGraph n (longPart r n) 0 true).edgeFinset.card:ℝ)=2*n*(longPart r n)+n*(n-1) := by
        have cast_eq := congrArg (fun m : ℕ=>(m:ℝ)) e
        push_cast [Nat.cast_sub hn] at cast_eq
        exact cast_eq
      field_simp
      linear_combination -he
  · apply IsBigO.of_bound (1+r)
    filter_upwards with n
    rw [split_matchingNumber _ _ _ _ (room hr n),split_vertex_count]
    simp only [add_zero,Nat.cast_add,Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    dsimp [longPart]
    linarith [Nat.floor_le (mul_nonneg pos.le (Nat.cast_nonneg (α:=ℝ) n)),
      show (1+r)*(n:ℝ)=n+r*n by ring]
  · apply no_split_normal (δ:=(r-1)/2) _ _ _ (by linarith)
    filter_upwards [b.eventually_const_lt (show 1+(r-1)/2<r by linarith),eventually_ge_atTop 1] with n hn hn'
    exact (le_div_iff₀ (show 0<(n:ℝ) by positivity)).mp hn.le

/-- Kahn's complete bipartite graphs violate both conjectures on page 5. -/
theorem kahn_example {r : ℝ} (hr : 1<r) :
    (fun n=>(Fintype.card (Vertices n (longPart r n) 0):ℝ)) =O[atTop]
      (fun n=>(matchingNumber (splitGraph n (longPart r n) 0 false):ℝ)) ∧
    (fun n=>(Fintype.card (Vertices n (longPart r n) 0):ℝ)^2) =O[atTop]
      (fun n=>((splitGraph n (longPart r n) 0 false).edgeFinset.card:ℝ)) ∧
    ¬Normal (fun n=>matchingPolynomial (splitGraph n (longPart r n) 0 false)) := by
  obtain ⟨density,linear,bad⟩ := matching_limits hr false
  have rp : 0<r := by linarith
  let d := densityAt r false/2
  have dp : 0<d := by dsimp [d,densityAt]; positivity
  have less : d<densityAt r false := by dsimp [d] at *; linarith
  refine ⟨linear,IsBigO.of_bound (1/d) ?_,bad⟩
  filter_upwards [density.eventually_const_lt less,eventually_ge_atTop 1] with n hn hpos
  let N := (Fintype.card (Vertices n (longPart r n) 0):ℝ)
  have np : 0<N := by dsimp [N]; rw [split_vertex_count]; push_cast; positivity
  change d<_/N^2 at hn
  simp only [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  change N^2≤1/d*_
  rw [one_div,←div_eq_inv_mul,le_div_iff₀ dp,mul_comm]
  exact ((lt_div_iff₀ (sq_pos_of_pos np)).mp hn).le

/-- At density zero the second hypothesis is exactly the sparsity condition. -/
theorem remark3_1_i {V : ℕ→Type*} [∀n,Fintype (V n)] [∀n,DecidableEq (V n)]
    (G : ∀n,SimpleGraph (V n)) (live : ∀ᶠ n in atTop,0<matchingNumber (G n))
    (linear : (fun n=>(Fintype.card (V n):ℝ)) =O[atTop] (fun n=>(matchingNumber (G n):ℝ)))
    (ratio : Tendsto (fun n=>((G n).edgeFinset.card:ℝ)/(Fintype.card (V n):ℝ)^2) atTop (𝓝 0)) :
    Normal (fun n=>matchingPolynomial (G n)) := by
  apply corollary3_1 G live linear
  apply (isLittleO_iff_tendsto ?_).mpr ratio
  intro n hn
  have z : Fintype.card (V n)=0 := by simpa using hn
  haveI := Fintype.card_eq_zero_iff.mp z
  simp [SimpleGraph.edgeFinset]

/-- Every density in the stated interval has a sequence with a macroscopic
matching and a nonvanishing coefficient atom. Completing the smaller shore
provides the endpoint. -/
theorem remark3_1_ii {d : ℝ} (pos : 0<d) (quarter : d≤1/4) :
    ∃ r : ℝ, 1<r ∧ ∃ c : Bool, densityAt r c=d ∧
      Tendsto (fun n=>((splitGraph n (longPart r n) 0 c).edgeFinset.card:ℝ)/
        (Fintype.card (Vertices n (longPart r n) 0):ℝ)^2) atTop (𝓝 d) ∧
      (fun n=>(Fintype.card (Vertices n (longPart r n) 0):ℝ)) =O[atTop]
        (fun n=>(matchingNumber (splitGraph n (longPart r n) 0 c):ℝ)) ∧
      ¬Normal (fun n=>matchingPolynomial (splitGraph n (longPart r n) 0 c)) := by
  suffices h : ∃ r : ℝ,1<r ∧ ∃ c : Bool,densityAt r c=d by
    obtain ⟨r,hr,c,hc⟩ := h
    exact ⟨r,hr,c,hc,hc ▸ (matching_limits hr c)⟩
  rcases lt_or_eq_of_le quarter with lt|rfl
  · let s := sqrt (1-4*d)
    have hs : 0≤s := sqrt_nonneg _
    have sq : s^2=1-4*d := sq_sqrt (by linarith)
    let r := (1-2*d+s)/(2*d)
    have dr : 0<2*d := by positivity
    have hr : 1<r := (lt_div_iff₀ dr).mpr (by linarith)
    refine ⟨r,hr,false,?_⟩
    change (2*r+0)/(2*(1+r)^2)=d
    rw [div_eq_iff (by positivity)]
    dsimp [r]
    field_simp [dr.ne']
    nlinarith [sq]
  · have sq := sq_sqrt (show (0:ℝ)≤2 by norm_num)
    refine ⟨1+sqrt 2,by linarith [sqrt_pos_of_pos (show (0:ℝ)<2 by norm_num)],true,?_⟩
    dsimp [densityAt]
    field_simp
    nlinarith

end
end GraphPolyNormal.Examples
