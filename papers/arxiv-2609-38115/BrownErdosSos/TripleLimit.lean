import BrownErdosSos.TripleAllPairs

namespace BrownErdosSos.Triple
open Finset Filter
open scoped Classical Topology
noncomputable section

private theorem deletion_cost {L : ℝ} (hl : (1:ℝ)/6≤L) {n s m a e b k : ℕ}
    (s4 : 4≤s) (sn : s≤n) (rest : m≤n-s) (bk : b≤k)
    (step : e≤a+b+(n-s)) (ind : (a:ℝ)≤L*(m:ℝ)^2+k*m) :
    (e:ℝ)≤L*(n:ℝ)^2+k*n := by
  have nonneg : 0≤L := by linarith
  have mpos : (0:ℝ)≤m := by positivity
  have mn : m+s≤n := by omega
  have ms : (m:ℝ)+s≤n := by exact_mod_cast mn
  have sm : (s:ℝ)≤n := by exact_mod_cast sn
  have large : (4:ℝ)≤s := by exact_mod_cast s4
  have tpos : (0:ℝ)≤n-s := by linarith
  have diff : (n:ℝ)-s ≤ L*((n:ℝ)^2-((n:ℝ)-s)^2) := by
    have sq : 6*((n:ℝ)-s)≤(n:ℝ)^2-((n:ℝ)-s)^2 := by
      nlinarith [mul_nonneg tpos (sub_nonneg.mpr large),sq_nonneg (s:ℝ)]
    calc
      _ = (1/6)*(6*((n:ℝ)-s)) := by ring
      _ ≤ L*(6*((n:ℝ)-s)) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left sq nonneg
  have smaller : L*(m:ℝ)^2≤L*((n:ℝ)-s)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mpos (by linarith) 2) nonneg
  have linear := mul_le_mul_of_nonneg_left ms (by positivity : (0:ℝ)≤k)
  have old : (e:ℝ)≤a+b+(n-s:ℕ) := by exact_mod_cast step
  rw [Nat.cast_sub sn] at old
  have base : (b:ℝ)≤k := by exact_mod_cast bk
  have one : (k:ℝ)≤k*s := by nlinarith [mul_nonneg (by positivity : (0:ℝ)≤k) (show (0:ℝ)≤s-1 by linarith)]
  linarith only [old,base,one,linear,smaller,ind,diff]

/-- Specialization of the deletion argument of Delcourt and Postle to simple triples.
The additive linear term accommodates all finite sizes. -/
theorem global_cap {k : ℕ} {L : ℝ} (hl : (1:ℝ)/6≤L) (cap : SeedBound k L)
    {V : Type} (H : Graph V) (un : Uniform H 3) (free : Free H (k+2) k) :
    (H.card:ℝ)≤L*((vertices H).card:ℝ)^2+k*(vertices H).card := by
  rcases defect_or_strict free with ok|⟨B,b⟩
  · have upper := strict_density_bound H cap (by linarith) un ok
    linarith [show (0:ℝ)≤(k:ℝ)*(vertices H).card by positivity]
  · have sc := defect_vertices un b
    have sn := card_le_card (vertices_mono b.sub)
    have rem := card_le_card (remain_vertices (H:=H) (B:=B))
    rw [card_sdiff_of_subset (vertices_mono b.sub)] at rem
    have old := b.bad.2.1
    have next := global_cap hl cap (remains H B) (un.mono (filter_subset ..)) (free.mono (filter_subset ..))
    exact deletion_cost hl sc sn rem old.le (peel_count un free b) next
termination_by (vertices H).card
decreasing_by
  have fewer := card_le_card (remain_vertices (H:=H) (B:=B))
  rw [card_sdiff_of_subset (vertices_mono b.sub)] at fewer
  omega

theorem extremal_cap {k : ℕ} {L : ℝ} (hl : (1:ℝ)/6≤L) (cap : SeedBound k L) (n : ℕ) :
    (f 3 n (k+2) k:ℝ)≤L*(n:ℝ)^2+k*n := by
  let b := ⌊L*(n:ℝ)^2+k*n⌋₊
  have pos : 0≤L := by linarith
  have bound : f 3 n (k+2) k≤b := by
    apply maximum_le
    intro H un free
    have card : (vertices H).card≤n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    have rc : ((vertices H).card:ℝ)≤n := by exact_mod_cast card
    apply Nat.le_floor
    exact (global_cap hl cap H un free).trans
      (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) rc 2) pos)
        (mul_le_mul_of_nonneg_left rc (by positivity)))
  exact (show (f 3 n (k+2) k:ℝ)≤b by exact_mod_cast bound).trans (Nat.floor_le (by positivity))

theorem strict_lower {k : ℕ} (large : 4≤k) (even : Even k) {L : ℝ} (cap : SeedBound k L) :
    (1:ℝ)/6<L := by
  obtain ⟨A,strict,girth,ratio⟩ := seed_for_even large even
  have b := @cap A.V A.finite A.seed strict girth
  linarith

/-- The required instance of the ordinary triple-system limit, after transferring
the arbitrary finite seeds by Lemma 3.4. -/
theorem ordinary_limit_of_seed_bound {k : ℕ} (large : 4≤k) (even : Even k)
    (cap : SeedBound k (liminf (density 3 2 k) atTop)) :
    Tendsto (density 3 2 k) atTop (𝓝 (liminf (density 3 2 k) atTop)) ∧
        (1:ℝ)/6<liminf (density 3 2 k) atTop := by
  let L := liminf (density 3 2 k) atTop
  have lower : (1:ℝ)/6<L := strict_lower large even cap
  refine ⟨?_,lower⟩
  have hi : atTop.IsBoundedUnder (·≤·) (density 3 2 k) :=
    isBoundedUnder_of_eventually_le (.of_forall fun n=>density_le 3 2 k n (by decide))
  have lo : atTop.IsBoundedUnder (·≥·) (density 3 2 k) :=
    isBoundedUnder_of_eventually_ge (a:=0) (.of_forall fun n=>by unfold density; positivity)
  apply tendsto_of_le_liminf_of_limsup_le le_rfl _ hi lo
  apply (limsup_le_iff lo.isCoboundedUnder_le hi).mpr
  intro z hz
  change L<z at hz
  have van := tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)
  filter_upwards [van.eventually_lt_const (show 0<z-L by linarith),eventually_gt_atTop (0:ℕ)] with n small np
  have b := extremal_cap lower.le cap n
  change (k:ℝ)/n<z-L at small
  have pos : (0:ℝ)<n := by exact_mod_cast np
  change (f 3 n _ k:ℝ)/(n:ℝ)^2<z
  apply (div_lt_iff₀ (by positivity)).mpr
  have step := (div_lt_iff₀ pos).mp small
  have scaled := mul_lt_mul_of_pos_right step pos
  simpa using (show (f 3 n (k+2) k:ℝ)<z*(n:ℝ)^2 by nlinarith)

end
end BrownErdosSos.Triple
