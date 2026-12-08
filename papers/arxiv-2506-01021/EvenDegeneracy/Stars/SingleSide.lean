import EvenDegeneracy.Stars.Partial

namespace EvenDegeneracy.Stars.Side
open Finset Random CliquePowers.Entropy Filter Real
open scoped Classical Topology
noncomputable section
universe u

private theorem twice_close {X : Type*} [Fintype X] {ε : ℝ} (_pos : 0≤ε) (small : 2*ε<1)
    {P Q R : Law X} (pq : Close ε P Q) (qr : Close ε Q R) : Close (2*ε) P R := by
  have h : ε<1 := by linarith
  have step {a b c : ℝ} (nc : 0≤c) (ab : (1-ε)*b≤a) (bc : (1-ε)*c≤b) :
      (1-2*ε)*c≤a := by
    have m := mul_le_mul_of_nonneg_left bc (sub_nonneg.mpr h.le)
    nlinarith [mul_nonneg (sq_nonneg ε) nc]
  apply close_of_mul_bounds small
  · intro x
    exact step (R.nonneg x) (close_mass_bounds P Q h pq x).1 (close_mass_bounds Q R h qr x).1
  · intro x
    exact step (P.nonneg x) (close_mass_bounds Q R h qr x).2 (close_mass_bounds P Q h pq x).2

theorem eventually_small_error {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∀ᶠ η : ℕ in atTop, exp (-(η:ℝ)*(pStar p)^2/30)<1/4 := by
  let c : ℝ := (pStar p)^2/30
  have hc : 0<c := div_pos (sq_pos_of_pos (Bipartite.pStar_pos hp hq)) (by norm_num)
  have limit : Tendsto (fun η : ℕ => exp (-(c*(η:ℝ)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  filter_upwards [limit.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with η small
  have he : -(η:ℝ)*(pStar p)^2/30 = -(c*(η:ℝ)) := by dsimp [c]; ring
  simpa only [he] using small

/-- Lemma 5.7 for the edge coordinates of one surviving side, with the
quantitative error before it is absorbed in the exponential estimate. -/
theorem lemma5_7 {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∀ᶠ η : ℕ in atTop, ∀ (V : Type u) [Fintype V] [LinearOrder V] {s N : ℕ}
      (D : Side V s N), s≤N → 2*η≤N → η≤(D.rightOutside η).card →
      (Fintype.card V:ℝ)≤exp ((η:ℝ)*(pStar p)^2/10) → ∀ x : Pair V→Bit,
      Close (4*exp (-(η:ℝ)*(pStar p)^2/30)) (D.selected p hp hq (D.rawInfo η) x)
        (D.selected p hp hq (D.partialInfo η) x) := by
  filter_upwards [Bipartite.lemma3_16.{u,u} hp hq,eventually_small_error hp hq,
    eventually_ge_atTop (1:ℕ)] with η bip err ηp V _ _ s N D sn sep width cap x
  let ε := exp (-(η:ℝ)*(pStar p)^2/30)
  have epos : 0<ε := exp_pos _
  have es : ε<1/4 := err
  obtain ⟨early,late⟩ := D.window_sizes η (by omega)
  have leftWidth := width.trans (card_le_card (D.right_left (η:=η)))
  have bound (S : Finset V) : (Fintype.card (↥S):ℝ)≤exp ((η:ℝ)*(pStar p)^2/10) := by
    refine le_trans ?_ cap
    exact_mod_cast (by simpa using S.card_le_univ : Fintype.card (↥S)≤Fintype.card V)
  have lo (S : Finset V) (hs : η≤S.card) : η≤Fintype.card (↥S) := by simpa using hs
  have ne (S : Finset V) (hs : η≤S.card) : S.Nonempty := card_pos.mp (by omega)
  have first := D.claim5_16 η hp hq (ε:=ε) (by linarith) sep (ne _ early.ge) (ne _ leftWidth)
    (bip _ _ (lo _ early.ge) (lo _ leftWidth) (bound _) (bound _)) x
  have second := D.claim5_18 η hp hq (ε:=ε) (by linarith) sep (ne _ late.ge) (ne _ width)
    (bip _ _ (lo _ late.ge) (lo _ width) (bound _) (bound _)) x
  have raw : D.selected p hp hq (D.rawInfo η) x=D.selected p hp hq (D.finalInfo η) x := by
    unfold selected
    rw [atValue_congr _ (f:=D.rawInfo η) (g:=D.finalInfo η) x _ (fun y=>D.raw_iff η sep sn y x)]
  rw [raw,←D.base_law η hp hq x]
  change Close (4*ε) _ _
  rw [show 4*ε=2*(2*ε) by ring]
  exact twice_close (by positivity) (by linarith) first second

end
end EvenDegeneracy.Stars.Side
