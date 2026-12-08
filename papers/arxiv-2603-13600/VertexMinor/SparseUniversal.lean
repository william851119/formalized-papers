import VertexMinor.FixedPair
import VertexMinor.FixedCommon
import VertexMinor.AppendixUnion
import VertexMinor.SparseRegime
import EvenDegeneracy.Random.Failure

namespace VertexMinor
open Finset Filter Real SimpleGraph CliquePowers.Entropy EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {n k : ℕ} {p : ℝ}

private theorem good_failure (h : SparseRegime n p k) (hp : 0≤p) (hq : p≤1) :
    prob (graphLaw (Fin n) p hp hq) (fun G=>¬Good G k) ≤ exp (-p*n/200) := by
  apply le_trans (missing_paths_union _ h.fit (exp_pos _).le _) h.paths_error
  intro F size u v ne
  have out : Fᶜ.card=n-k^2 := by rw [card_compl,Fintype.card_fin,size]
  have fixed := FreshEdges.fixed_pair F u v ne hp hq
  simpa only [size] using fixed.trans (h.pair_error (by simpa only [size] using h.mean out))

/-- Lemma A.3, with the numerical hypotheses from the proof made explicit. -/
theorem lemmaA_3 (h : SparseRegime n p k) (hp : 0≤p) (hq : p≤1) :
    1-exp (-p*n/200) ≤ prob (graphLaw (Fin n) p hp hq) (fun G=>Good G k) := by
  have fail := good_failure h hp hq
  rw [prob_compl] at fail
  linarith

private theorem common_failure (h : SparseRegime n p k) (hp : 0≤p) (hq : p≤1) :
    prob (graphLaw (Fin n) (1-p) (sub_nonneg.mpr hq) (by linarith)) (fun G=>¬CommonNeighborSets G (k^2))
       ≤ exp (-(n:ℝ)/8) := by
  apply le_trans (missing_common_union _ _ (exp_pos _).le _) h.common_error
  intro F size
  rw [FreshEdges.fixed_common, size]
  have small : 1-(1-p)^(k^2) ≤ exp (-(1:ℝ)/2) := by
    linarith [h.witness_prob,add_one_le_exp (-(1:ℝ)/2)]
  have nn : 0≤1-(1-p)^(k^2) := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hq) (by linarith))
  have out : (n:ℝ)/2≤Fᶜ.card := by
    rw [card_compl,Fintype.card_fin,size,Nat.cast_sub h.fit,Nat.cast_pow]
    linarith [h.space]
  exact (pow_le_pow_left₀ nn small _).trans (by rw [←exp_nat_mul,exp_le_exp]; linarith)

/-- Lemma A.5, for the denser complementary distribution. -/
theorem lemmaA_5 (h : SparseRegime n p k) (hp : 0≤p) (hq : p≤1) :
    1-exp (-(n:ℝ)/8) ≤ prob (graphLaw (Fin n) (1-p) (sub_nonneg.mpr hq) (by linarith))
      (fun G=>CommonNeighborSets G (k^2)) := by
  have fail := common_failure h hp hq
  rw [prob_compl] at fail
  linarith

private theorem union_two {X : Type*} [Fintype X] (P : Law X) (E F : X→Prop) :
    prob P (fun x=>E x ∨ F x)≤prob P E+prob P F := by
  let events (i : Bool) := if i then E else F
  have h := prob_union_le P events
  apply (prob_mono P _ _ ?_).trans
    (show prob P (fun x=>∃i,events i x)≤prob P E+prob P F from by simpa [events,Fintype.sum_bool,add_comm] using h)
  intro x alt
  rcases alt with e|f
  · exact ⟨true,e⟩
  · exact ⟨false,f⟩

/-- The two probability estimates before their common simplification in Theorem 1.4. -/
theorem sparse_universality (h : SparseRegime n p k) (hp : 0≤p) (hq : p≤1) :
    1-exp (-p*n/200) ≤ prob (graphLaw (Fin n) p hp hq) (fun G=>Universal G k) ∧
    1-(exp (-p*n/200)+exp (-(n:ℝ)/8)) ≤ prob (graphLaw (Fin n) (1-p) (by linarith) (by linarith))
      (fun G=>Universal G k) := by
  refine ⟨(lemmaA_3 h hp hq).trans (prob_mono _ _ _ (fun _=>universal_of_good)),?_⟩
  let P := graphLaw (Fin n) (1-p) (sub_nonneg.mpr hq) (by linarith)
  have comp : prob P (fun G=>¬Good Gᶜ k)≤exp (-p*n/200) := by
    rw [←prob_after_push P (fun G=>Gᶜ) (fun G=>¬Good G k)]
    dsimp only [P]
    rw [FreshEdges.complement_law]
    have transport {x y : ℝ} (eq : x=y) (lx : 0≤x) (ux : x≤1) (ly : 0≤y) (uy : y≤1) :
        graphLaw (Fin n) x lx ux=graphLaw (Fin n) y ly uy := by subst y; rfl
    rw [transport (sub_sub_cancel 1 p) _ _ hp hq]
    exact good_failure h hp hq
  have bad := (prob_mono P (fun G=>¬Universal G k) (fun G=>¬Good Gᶜ k ∨ ¬CommonNeighborSets G (k^2))
    (fun G bad=>by by_contra! ok; exact bad (universal_of_good_complement ok.1 ok.2))).trans
      (union_two P (fun G=>¬Good Gᶜ k) (fun G=>¬CommonNeighborSets G (k^2)))
  rw [prob_compl] at bad
  change _≤prob P _
  linarith [comp,common_failure h hp hq]

/-- Theorem 1.4. Both sparse and dense random graphs are universal on floor(p√n) roots
with probability at least 1 − 2 exp(−pn/200), uniformly over the stated interval. -/
theorem theorem1_4 : ∀ᶠ n : ℕ in atTop, ∀p : ℝ, (hp : 0<p) → (hq : p<1) →
    1/sqrt n≤p → p≤(n:ℝ)^(-(1/3:ℝ))/2 →
    let k := ⌊p*sqrt n⌋₊
    1-2*exp (-p*n/200) ≤ prob (graphLaw (Fin n) p hp.le hq.le) (fun G=>Universal G k) ∧
    1-2*exp (-p*n/200) ≤ prob (graphLaw (Fin n) (1-p) (by linarith) (by linarith)) (fun G=>Universal G k) := by
  filter_upwards [eventually_sparse_regime] with n hn
  intro p hp hq lo hi k
  have both := sparse_universality (hn p lo hi) hp.le hq.le
  have err : exp (-(n:ℝ)/8)≤exp (-p*n/200) := exp_le_exp.mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (show 0≤(n:ℝ) by positivity)])
  constructor <;> linarith [both.1,both.2,exp_pos (-p*n/200)]

end
end VertexMinor
