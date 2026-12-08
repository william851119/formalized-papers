import EvenDegeneracy.Random.Rectangle
import EvenDegeneracy.Random.BalancedScale

namespace EvenDegeneracy.Random.Bipartite
open Finset Real Filter CliquePowers.Entropy
open scoped Classical Topology
noncomputable section
universe u v

theorem ordered_3_16 {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∀ᶠ η : ℕ in atTop, ∀ n N : ℕ, η≤N → N≤n → (n:ℝ)≤exp (η*(pStar p)^2/10) →
      FixParityUniform (exp (-(η:ℝ)*(pStar p)^2/30)) (rectangleLaw (Fin n) (Fin N) p hp.le hq.le) 0 := by
  have sp := pStar_pos hp hq
  obtain ⟨k,_,kp,scale⟩ := scale_3_16 sp (pStar_half p)
  haveI : Nonempty (Fin k) := ⟨⟨0,kp⟩⟩
  filter_upwards [scale,lemma3_17 hp hq,eventually_ge_atTop (1:ℕ)] with η sizes block ηp n N lo hi bound
  haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨parts,norm,small⟩ := sizes N n lo hi
  have positive : (0:ℝ)<η := by exact_mod_cast (by omega : 0<η)
  have es : exp (-(η:ℝ)*(pStar p)^2/20)<1 := exp_lt_one_iff.mpr (by nlinarith [mul_pos positive (sq_pos_of_pos sp)])
  let W (j : Fin k) := Fin (blockWidth N k j)
  have each (j : Fin k) : FixParityUniform (exp (-(η:ℝ)*(pStar p)^2/20)) (rectangleLaw (Fin n) (W j) p hp.le hq.le) 0 :=
    block n _ (parts j).1 bound (parts j).2
  have combined := rectangle_blocks hp.le hq.le es small (by simpa only [Fintype.card_fin] using norm) each
  have card : Fintype.card (Σj,W j)=Fintype.card (Fin N) := by
    simp only [W,Fintype.card_sigma,Fintype.card_fin,sum_widths N k kp]
  let e := Fintype.equivOfCardEq card
  exact rectangle_relabel (Equiv.refl (Fin n)) e hp.le hq.le small combined

/-- Lemma 3.16 on arbitrary finite bipartitions. The threshold is uniform in the vertex sets. -/
theorem lemma3_16 {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∀ᶠ η : ℕ in atTop, ∀ (L : Type u) (R : Type v) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R],
      η≤Fintype.card L → η≤Fintype.card R →
      (Fintype.card L:ℝ)≤exp (η*(pStar p)^2/10) → (Fintype.card R:ℝ)≤exp (η*(pStar p)^2/10) →
      FixParityUniform (exp (-(η:ℝ)*(pStar p)^2/30)) (rectangleLaw L R p hp.le hq.le) 0 := by
  filter_upwards [ordered_3_16 hp hq,eventually_ge_atTop (1:ℕ)] with η bound ηpos L R _ _ _ _ hlo hro hhi hrhi
  have small : exp (-(η:ℝ)*(pStar p)^2/30)<1 := by
    have pos : (0:ℝ)<η := by exact_mod_cast (by omega : 0<η)
    apply exp_lt_one_iff.mpr
    nlinarith [mul_pos pos (sq_pos_of_pos (pStar_pos hp hq))]
  apply rectangle_relabel (Fintype.equivFin L).symm (Fintype.equivFin R).symm hp.le hq.le small
  rcases le_total (Fintype.card R) (Fintype.card L) with h|h
  · exact bound _ _ hro h hhi
  · exact rectangle_swap hp.le hq.le small (bound _ _ hlo h hrhi)

end
end EvenDegeneracy.Random.Bipartite
