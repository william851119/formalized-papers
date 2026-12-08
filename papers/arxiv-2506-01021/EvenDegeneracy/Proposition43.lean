import EvenDegeneracy.GeneralRun

namespace EvenDegeneracy.UW.Input
open Filter Finset Random Real Asymptotics CliquePowers.Entropy
open scoped Topology Classical
noncomputable section
variable {V : ℕ→Type*} [∀n,Fintype (V n)] [∀n,LinearOrder (V n)] {s : ℕ→ℕ}

/-- The output tolerance for arbitrary input sequences satisfying Proposition 4.3. -/
def tolerance (I : ∀n,Input (V n) (s n)) (n : ℕ) : ℝ :=
  (n:ℝ)^(3/4:ℝ)+(I n).a.length+2*|((I n).W.card:ℝ)-(n:ℝ)/2|

private theorem input_limits (I : ∀n,Input (V n) (s n))
    (size : ∀n,Fintype.card (V n)=n)
    (hu : Tendsto (fun n=>((I n).u.length:ℝ)/n) atTop (𝓝 (1/2:ℝ)))
    (hw : Tendsto (fun n=>((I n).W.card:ℝ)/n) atTop (𝓝 (1/2:ℝ))) :
    Tendsto (fun n=>tolerance I n/n) atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop, ((I n).a.length:ℝ)+(I n).u.length/2+(n:ℝ)^(3/4:ℝ)≤n/3) ∧
    (∀ᶠ n : ℕ in atTop, 9*(n:ℝ)/20≤(I n).W.card) := by
  have ha : Tendsto (fun n=>((I n).a.length:ℝ)/n) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub (hu.add hw)
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have np : (n:ℝ)≠0 := by positivity
    have total := (I n).total
    rw [size] at total
    have eq : (n:ℝ)=(I n).a.length+(I n).u.length+(I n).W.card := by exact_mod_cast total
    change 1-(_/_+_/_)=_
    field_simp
    linarith
  have far : Tendsto (fun n=>|((I n).W.card:ℝ)-(n:ℝ)/2|/n) atTop (𝓝 0) := by
    have h := (hw.sub_const (1/2:ℝ)).abs
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have np : (n:ℝ)≠0 := by positivity
    change |((I n).W.card:ℝ)/n-1/2|=_
    calc
      _ = |(((I n).W.card:ℝ)-(n:ℝ)/2)/(n:ℝ)| := by congr 1; field_simp
      _ = _ := by rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  have hp := power_sublinear (by norm_num : (3/4:ℝ)<1)
  refine ⟨?_,?_,?_⟩
  · simpa [tolerance,add_div,mul_div_assoc] using (hp.add ha).add (far.const_mul 2)
  · have h := (ha.add (hu.div_const 2)).add hp
    norm_num at h
    filter_upwards [h.eventually_lt_const (by norm_num : (1/4:ℝ)<1/3),
      eventually_ge_atTop (1:ℕ)] with n small hn
    have np : 0<(n:ℝ) := by positivity
    change ((I n).a.length:ℝ)/n+((I n).u.length:ℝ)/n/2+(n:ℝ)^(3/4:ℝ)/n<1/3 at small
    field_simp at small
    linarith
  · filter_upwards [hw.eventually_const_lt (by norm_num : (9/20:ℝ)<1/2),
      eventually_ge_atTop (1:ℕ)] with n large hn
    have np : 0<(n:ℝ) := by positivity
    exact le_of_lt (by linarith [(lt_div_iff₀ np).mp large])

/-- Proposition 4.3. Uniformly over every feasible initial revelation, the
actual removal process succeeds with the stated sublinear output window. -/
theorem proposition4_3 (I : ∀n,Input (V n) (s n)) (size : ∀n,Fintype.card (V n)=n)
    {α p c C : ℝ} (ha : 0<α) (half : α<1/2) (hp : 0<p) (hq : p<1)
    (hc : 0<c) (hC : 0<C)
    (hu : Tendsto (fun n=>((I n).u.length:ℝ)/n) atTop (𝓝 (1/2:ℝ)))
    (hw : Tendsto (fun n=>((I n).W.card:ℝ)/n) atTop (𝓝 (1/2:ℝ)))
    (lower : ∀ᶠ n : ℕ in atTop,c*(n:ℝ)^(1/2+α)≤s n)
    (upper : ∀ᶠ n : ℕ in atTop,(s n:ℝ)≤C*(n:ℝ)^(1/2+α))
    (balanced : ∀ᶠ n : ℕ in atTop,(I n).Balanced) :
    Tendsto (fun n=>tolerance I n/n) atTop (𝓝 0) ∧
    ∃ K : ℝ,0<K ∧ ∀ᶠ n : ℕ in atTop,∀ info : SimpleGraph (I n).A × (↥(I n).A→Bit) × Bit,
      ∀ init : 0<prob (graphLaw (V n) p hp.le hq.le) (fun H=>revealed (I n).A H=info),
      1-exp (-(K*(n:ℝ)^(1/2-α))) ≤
        prob (partiallyRevealed p hp.le hq.le (I n).A info init) ((I n).Output n (tolerance I n)) := by
  let b := 1/2-α
  have bp : 0<b := by dsimp [b]; linarith
  have small : b<1/2 := by dsimp [b]; linarith
  have complement : 1-b=1/2+α := by dsimp [b]; ring
  have rp := block_rate_pos hc hC
  obtain ⟨tol,space,side⟩ := input_limits I size hu hw
  obtain ⟨K,kp,loss⟩ := flexible_run_loss bp small rp hp
  refine ⟨tol,K,kp,?_⟩
  have grids := general_block_sizes bp small hc hC s (fun n=>(I n).W.card)
    (by simpa only [complement] using lower) (by simpa only [complement] using upper) side
  have bias := flexible_row_small bp rp (show 0<pStar p from lt_min hp (sub_pos.mpr hq))
  filter_upwards [space,grids,bias,balanced,loss,eventually_ge_atTop (16:ℕ)] with n room grid tiny bal err large
  intro info init
  apply (sub_le_sub_left err 1).trans
  apply ((I n).within_probability hp.le hq.le (size n) large bal room
    (grid.1 _ ((I n).lower_bin bal 0)) grid.2 tiny info init).trans
  exact prob_mono _ _ _ (fun G h=>(I n).within_output (size n) G h)

end
end EvenDegeneracy.UW.Input
