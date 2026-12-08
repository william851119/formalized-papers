import TightJoints.MassBoundary
import Mathlib.Topology.Sequences

namespace TightJoints.Mass
open Finset Filter
open scoped Topology Classical
noncomputable section
variable {P L : Type*} [Fintype P] [Fintype L] [Nonempty P]

def normalized (z : P → ℝ) (p : P) := z p / ∑ q,z q

theorem normalized_total (z : P → ℝ) (pos : ∀ p,0<z p) : ∑ p, normalized z p=1 := by
  simp only [normalized,div_eq_mul_inv,←sum_mul]
  exact mul_inv_cancel₀ (mass_pos z pos univ_nonempty).ne'

theorem score_normalized (N : L → Finset P) (w : L → ℝ) (z : P → ℝ) (pos : ∀ p,0<z p) :
    score N w (normalized z)=score N w z := by
  funext p
  unfold score
  apply sum_congr rfl
  intro l _
  congr 1
  by_cases h : p∈N l
  · simp only [share,if_pos h,normalized,div_eq_mul_inv,←sum_mul]
    have nz := (mass_pos z pos univ_nonempty).ne'
    simpa only [div_eq_mul_inv] using div_div_div_cancel_right₀ nz (z p) (∑ q∈N l,z q)
  · simp only [share,if_neg h]

/-- The compactness step in the proof of Lemma 3.11. Normalize the priority
vectors to sum one. Strict cut inequalities exclude every proper positive
support at a limit point, so the limiting priorities are all positive. -/
theorem realize (N : L → Finset P) (live : ∀ l,(N l).Nonempty)
    (w : L → ℝ) (μ : ℝ)
    (cuts : ∀ T : Finset P, T.Nonempty → T≠univ →
      μ*T.card < ∑ l∈KKEntropy.Joints.Balance.touched N T,w l)
    (z : ℕ → P → ℝ) (pos : ∀ n p,0<z n p)
    (lim : ∀ p, Tendsto (fun n => score N w (z n) p) atTop (𝓝 μ)) :
    ∃ y : P → ℝ, (∀ p,0<y p) ∧ ∀ p,score N w y p=μ := by
  let u (n : ℕ) := normalized (z n)
  have hp (n : ℕ) (p : P) : 0<u n p := div_pos (pos n p) (mass_pos _ (pos n) univ_nonempty)
  have hn (n : ℕ) : ∑ p, u n p=1 := normalized_total (z n) (pos n)
  have box (n : ℕ) : u n∈Set.Icc (0:P → ℝ) 1 := by
    refine ⟨fun p => (hp n p).le,fun p => ?_⟩
    exact (single_le_sum (fun q _ => (hp n q).le) (mem_univ p)).trans_eq (hn n)
  obtain ⟨y,hy,seq,strict,conv⟩ := isCompact_Icc.tendsto_subseq box
  have coord (p : P) := (tendsto_pi_nhds.mp conv) p
  have normalized_limit : ∑ p,y p=1 := by
    have a := tendsto_finsetSum (univ:Finset P) (fun p _ => coord p)
    exact tendsto_nhds_unique a (by simpa only [Function.comp_apply,hn] using
      (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)))
  have active : ∃ p,0<y p := by
    by_contra! hz
    have eq (p : P) : y p=0 := le_antisymm (hz p) (hy.1 p)
    simp [eq] at normalized_limit
  have rows (p : P) : Tendsto (fun n => score N w (u (seq n)) p) atTop (𝓝 μ) := by
    simp only [u,score_normalized N w _ (pos _)]
    exact (lim p).comp strict.tendsto_atTop
  have yPos := limit_positive N w μ cuts (u ∘ seq) y hy.1 active coord rows
  refine ⟨y,yPos,fun p => ?_⟩
  have mem : ∀ᶠ n in atTop,(u ∘ seq) n∈{v : P → ℝ | ∀ p,0<v p} :=
    Eventually.of_forall fun n => hp (seq n)
  have cont := (continuous_score N live w y yPos).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨conv,mem⟩)
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp cont p) (rows p)

end
end TightJoints.Mass
