import EdgeInducibility.Padding
import EdgeInducibility.BlowupCopies
import EdgeInducibility.Fractional
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

namespace EdgeInducibility
open Finset Filter SimpleGraph Real
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem blowup_transversals (w : V → ℕ) : ∏ v,w v ≤ copies G (blowup G w) := by
  have mem : (univ : Finset V)∈copySets G G := by
    apply (mem_copySets ..).mpr
    exact ⟨{
      toEquiv := ⟨fun v => ⟨v,mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
      map_rel_iff' := Iff.rfl }⟩
  exact (single_le_sum (f:=fun S : Finset V => ∏ v∈S,w v) (fun _ _ => Nat.zero_le _) mem).trans (blowup_copies G G w)

private def partSize (t : ℝ) (x : V → ℝ) (v : V) := ⌊t^(x v)⌋₊

private theorem parts_edges (t : ℝ) (ht : 1≤t) (x : V → ℝ) (valid : FractionalIndependent G x) :
    ((blowup G (partSize t x)).edgeFinset.card:ℝ) ≤ G.edgeFinset.card*t := by
  have pos : 0<t := zero_lt_one.trans_le ht
  have bound (e : Sym2 V) (he : e∈G.edgeFinset) : (edgeWeight (partSize t x) e:ℝ)≤t := by
    induction e using Sym2.inductionOn with
    | _ v u =>
      have adj : G.Adj v u := G.mem_edgeFinset.mp he
      rw [edgeWeight_mk,Nat.cast_mul]
      calc
        _ ≤ t^(x v)*t^(x u) := mul_le_mul (Nat.floor_le (rpow_nonneg pos.le _))
          (Nat.floor_le (rpow_nonneg pos.le _)) (Nat.cast_nonneg _) (rpow_nonneg pos.le _)
        _ = t^(x v+x u) := (rpow_add pos ..).symm
        _ ≤ t^((1:ℝ)) := rpow_le_rpow_of_exponent_le ht (valid.2 _ _ adj)
        _ = t := rpow_one _
  rw [blowup_edges,Nat.cast_sum]
  simpa using sum_le_sum bound

/-- Lemma 2.8, lower bound before taking the asymptotic limit. -/
theorem finite_fractional_blowup (noIsolates : ∀ v,∃ u,G.Adj v u) (x : V → ℝ)
    (valid : FractionalIndependent G x) (e : 0<G.edgeFinset.card) (m : ℕ) (hm : G.edgeFinset.card≤m) :
    ∏ v,⌊((m:ℝ)/G.edgeFinset.card)^(x v)⌋₊ ≤ edgeExtremum G m := by
  let t := (m:ℝ)/G.edgeFinset.card
  have he : 0<(G.edgeFinset.card:ℝ) := Nat.cast_pos.mpr e
  have ht : 1≤t := (one_le_div he).mpr (by exact_mod_cast hm)
  have size := parts_edges G t ht x valid
  have budget : (G.edgeFinset.card:ℝ)*t=m := by dsimp [t]; field_simp
  rw [budget] at size
  exact (blowup_transversals G (partSize t x)).trans (copies_le_edgeExtremum_of_le G _ noIsolates (Nat.cast_le.mp size))

private theorem floorRatio (e : ℕ) (he : 0<e) (a : ℝ) (ha : 0≤a) :
    Tendsto (fun m : ℕ => (⌊((m:ℝ)/e)^a⌋₊:ℝ)/((m:ℝ)/e)^a) atTop (𝓝 1) := by
  rcases ha.eq_or_lt with zero|pos
  · simp [←zero]
  · apply tendsto_nat_floor_div_atTop.comp
    exact (tendsto_rpow_atTop pos).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (Nat.cast_pos.mpr he))

/-- The product of the rounded part sizes has leading coefficient one. -/
theorem fractional_blowup_limit (e : ℕ) (he : 0<e) (x : V → ℝ) (nonneg : ∀ v,0≤x v) :
    Tendsto (fun m : ℕ => (∏ v,(⌊((m:ℝ)/e)^(x v)⌋₊:ℝ)) / ((m:ℝ)/e)^(∑ v,x v))
      atTop (𝓝 1) := by
  have parts := tendsto_finsetProd univ (fun v _ => floorRatio e he (x v) (nonneg v))
  simp only [prod_const_one] at parts
  apply parts.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have pos : 0<(m:ℝ)/e := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr he)
  rw [prod_div_distrib,rpow_sum_of_pos pos]

/-- Lemma 2.8 in the eventual inequality form of the paper's one-minus-o(1) lower bound. -/
theorem lemma2_8_lower (noIsolates : ∀ v,∃ u,G.Adj v u) (e : 0<G.edgeFinset.card)
    {ε : ℝ} (positive : 0<ε) : ∀ᶠ m : ℕ in atTop,
    (1-ε)*((m:ℝ)/G.edgeFinset.card)^(fractionalNumber G) ≤ (edgeExtremum G m:ℝ) := by
  obtain ⟨x,valid,optimal⟩ := fractional_attained G
  have tend := fractional_blowup_limit G.edgeFinset.card e x (fun v => (valid.1 v).1)
  rw [optimal] at tend
  filter_upwards [tend.eventually_const_lt (show 1-ε<1 by linarith),
      eventually_ge_atTop G.edgeFinset.card] with m ratio hm
  have pos : 0<(m:ℝ)/G.edgeFinset.card := div_pos (Nat.cast_pos.mpr (e.trans_le hm)) (Nat.cast_pos.mpr e)
  have bound := Nat.cast_le (α:=ℝ) |>.mpr (finite_fractional_blowup G noIsolates x valid e m hm)
  rw [Nat.cast_prod] at bound
  exact ((lt_div_iff₀ (rpow_pos_of_pos pos _)).mp ratio).le.trans bound

end
end EdgeInducibility
