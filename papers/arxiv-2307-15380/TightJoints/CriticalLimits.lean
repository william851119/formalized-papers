import TightJoints.MassCutLimit

namespace TightJoints.Mass
open Finset Filter Set
open scoped Topology Classical
noncomputable section
variable {P L : Type*} [Fintype P] [Fintype L]

omit [Fintype P] in
theorem above_mean (f : P → ℝ) (μ : ℝ) (S : Finset P)
    (h : μ*S.card < ∑ p∈S, f p) : ∃ p∈S, μ<f p := by
  by_contra! all
  have le := sum_le_sum (s:=S) all
  rw [sum_const,nsmul_eq_mul,mul_comm] at le
  exact h.not_ge le

theorem below_mean (f : P → ℝ) (μ : ℝ) (S : Finset P)
    (total : ∑ p, f p = μ*Fintype.card P)
    (h : μ*Sᶜ.card < ∑ p∈Sᶜ, f p) : ∃ p∈S, f p<μ := by
  by_contra! all
  have le := sum_le_sum (s:=S) all
  rw [sum_const,nsmul_eq_mul,mul_comm] at le
  have cover := sum_add_sum_compl S f
  rw [total] at cover
  have cnt : μ*S.card + μ*Sᶜ.card = μ*Fintype.card P := by rw [←mul_add,←Nat.cast_add]; simp
  linarith

/-- Lemma 3.14 in the finite incidence form shared by lines and curves.
Each column awards a fixed nonnegative weight in proportion to its
positive point priorities. The strict cut inequalities force the two
limiting groups to reverse their initial order. -/
theorem cut_conditions (N : L → Finset P) (live : ∀ l,(N l).Nonempty)
    (w : L → ℝ) (nonneg : ∀ l,0≤w l) (μ : ℝ)
    (total : ∑ l,w l=μ*Fintype.card P)
    (cuts : ∀ T : Finset P, T.Nonempty → T≠Finset.univ →
      μ*T.card < ∑ l∈KKEntropy.Joints.Balance.touched N T,w l)
    (U : Finset P) (upper : U.Nonempty) (lower : Uᶜ.Nonempty)
    (z : P → ℝ) (hp : ∀ p,0<z p) :
    (∀ p∈U, MonotoneOn (fun r => score N w (GapEnergy.scaled U z r) p) (Ioc 0 1)) ∧
    (∀ p∉U, AntitoneOn (fun r => score N w (GapEnergy.scaled U z r) p) (Ioc 0 1)) ∧
    ∃ l : P → EReal, (∀ s, Tendsto (fun r => (score N w (GapEnergy.scaled U z r) s : EReal))
      (𝓝[>] 0) (𝓝 (l s))) ∧ U.inf' upper l < Uᶜ.sup' lower l := by
  let f := score (fun l => dominant (N l) U) w z
  have lim (p : P) := EReal.tendsto_coe.mpr (score_limit N U w z hp p)
  have same : ∑ p, f p = μ*Fintype.card P :=
    (sum_score _ (fun l => dominant_live _ _ (live l)) w z hp).trans total
  have cut : μ*Uᶜ.card < ∑ p∈Uᶜ, f p := by
    rw [show (∑ p∈Uᶜ,f p)=_ from cut_sum N live U w z hp]
    exact cuts Uᶜ lower ((compl_ne_univ_iff_nonempty U).mpr upper)
  obtain ⟨b,hb,above⟩ := above_mean f μ Uᶜ cut
  obtain ⟨c,hc,below⟩ := below_mean f μ U same cut
  refine ⟨?_,?_,fun p => (f p:EReal),lim,?_⟩
  · intro p h x hx y hy xy
    exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      ((share_monotone (N l) U z hp p).1 h hx hy xy) (nonneg l)
  · intro p h x hx y hy xy
    exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      ((share_monotone (N l) U z hp p).2 h hx hy xy) (nonneg l)
  · exact (inf'_le (fun p => (f p:EReal)) hc).trans_lt
      ((EReal.coe_lt_coe_iff.mpr (below.trans above)).trans_le (le_sup' (fun p => (f p:EReal)) hb))

end
end TightJoints.Mass
