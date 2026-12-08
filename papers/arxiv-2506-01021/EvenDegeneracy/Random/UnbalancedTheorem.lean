import EvenDegeneracy.Random.UnbalancedLaw
import EvenDegeneracy.Random.BipartiteScale

namespace EvenDegeneracy.Random.Bipartite
open Finset Real Filter CliquePowers.Entropy
open scoped Classical Topology
noncomputable section

theorem pStar_pos {p : ℝ} (lo : 0<p) (hi : p<1) : 0<pStar p := lt_min lo (sub_pos.mpr hi)
theorem pStar_half (p : ℝ) : pStar p≤1/2 := by unfold pStar; exact min_le_iff.mpr (by rcases le_total p (1-p) with h|h <;> first | left; linarith | right; linarith)

/-- Lemma 3.17, with the threshold depending only on the edge probability. -/
theorem lemma3_17 {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∀ᶠ η : ℕ in atTop, ∀ n k : ℕ,
      5*(k:ℝ)/pStar p≤n → (n:ℝ)≤exp (η*(pStar p)^2/10) → (η:ℝ)*pStar p/10≤k →
      FixParityUniform (exp (-(η:ℝ)*(pStar p)^2/20))
        (push (iidBits p hp.le hq.le (Fin n × Fin k)) degreeVector) 0 := by
  have sp := pStar_pos hp hq
  filter_upwards [scale_3_17 sp (pStar_half p),eventually_ge_atTop (1:ℕ)] with η scale positive n k wide limit tall
  cases k with
  | zero =>
    simp only [Nat.cast_zero] at tall
    have hη : (0:ℝ)<η := by exact_mod_cast (by omega : 0<η)
    exact False.elim ((not_lt_of_ge tall) (by positivity))
  | succ m =>
    have wide' := (div_le_iff₀ sp).mp wide
    obtain ⟨hn,mask,budget,small⟩ := scale n m wide' limit tall
    exact unbalanced_finite hp.le hq.le n m (halfSide n) (fun i=>halfSide_sizes hn i.val) mask budget small

end
end EvenDegeneracy.Random.Bipartite
