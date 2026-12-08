import EvenDegeneracy.TerminalCell

namespace EvenDegeneracy
open Finset Real Random Asymptotics Recurrence OrderedBlocks UW CliquePowers.Entropy Filter
open scoped Classical Topology
noncomputable section

/-- Equation (5.5) on every admissible partial revelation. Both removals use
one ambient graph. Their remaining graphs are compared on each joint record. -/
theorem two_run_recurrence {α p b : ℝ} (hp : 0<p) (hq : p<1) (hb : 0<b) (half : b<1/2) (rel : 1-2*α=2*b) :
    ∀ᶠ n : ℕ in atTop,
      (1-2*runLoss b p n-comparisonLoss b (pStar p) n)*
        (1-(sizeWindow n (window b n)).sup' (window_nonempty b n) (fun i => failure α p hp.le hq.le i^2))
      ≤1-failure α p hp.le hq.le n := by
  let f := failure α p hp.le hq.le
  have star : 0<pStar p := lt_min hp (sub_pos.mpr hq)
  obtain ⟨K,kpos,loss⟩ := loss_absorbed hb half hp star
  filter_upwards [Plan.terminal_cell hp hq hb half rel,eventually_ready hb half,
    eventually_row_small hb star,loss,eventually_ge_atTop (16:ℕ)] with n onCell ready small combined large
  let s := Asymptotics.blocks b n
  have hs : 0<s := by have := ready.many; dsimp only [s]; omega
  let m := (sizeWindow n (window b n)).sup' (window_nonempty b n) f
  have nonneg := fun i => (failure_unit α p hp.le hq.le i).1
  have m0 : 0≤m := by
    obtain ⟨j,hj⟩ := window_nonempty b n
    exact (nonneg j).trans (le_sup' f hj)
  have m1 : m≤1 := sup'_le _ _ (fun j _ => (failure_unit α p hp.le hq.le j).2)
  rw [window_sup_sq b n f nonneg]
  change (1-2*runLoss b p n-comparisonLoss b (pStar p) n)*(1-m^2)≤_
  have run : 0≤runLoss b p n := by unfold runLoss; positivity
  have comp : 0≤comparisonLoss b (pStar p) n := by unfold comparisonLoss; positivity
  have eps : comparisonLoss b (pStar p) n≤1 := by
    have one : exp (-(K*(n:ℝ)^b))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg kpos.le (rpow_nonneg (Nat.cast_nonneg n) b)))
    linarith
  have pos : 0≤1-m^2 := by nlinarith [mul_nonneg m0 (sub_nonneg.mpr m1)]
  apply all_observations hp hq n (by
    refine (mul_le_mul_of_nonneg_right (show 1-2*runLoss b p n-comparisonLoss b (pStar p) n≤1 by linarith) pos).trans ?_
    nlinarith [sq_nonneg m])
  intro A admissible G₀ initial
  let D := (plans A).1
  obtain ⟨uni,_,cb,cc⟩ := partition_sides A
  have allParts (v : Fin n) : v∈D.A ∨ v∈D.U ∨ v∈D.W := by
    change v∈A ∨ v∈B A ∨ v∈C A
    by_cases a : v∈A
    · exact Or.inl a
    · exact Or.inr (mem_union.mp (uni.symm ▸ mem_sdiff.mpr ⟨mem_univ _,a⟩))
  have total : n=D.A.card+D.U.card+D.W.card := by
    change n=A.card+(B A).card+(C A).card
    rw [cb,cc,Fintype.card_fin]
    have a : A.card≤n := by simpa using card_le_univ A
    omega
  have balanced : |(D.U.card:ℝ)-D.W.card|≤1 := by
    change |((B A).card:ℝ)-(C A).card|≤1
    rw [cb,cc,Nat.cast_add]
    have md := Nat.mod_lt (Fintype.card (Fin n)-A.card) (by decide : 0<2)
    have small : (((Fintype.card (Fin n)-A.card)%2:ℕ):ℝ)≤1 := by exact_mod_cast (show (Fintype.card (Fin n)-A.card)%2≤1 by omega)
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) ((Fintype.card (Fin n)-A.card)%2)]
  have opp : n=D.opposite.A.card+D.opposite.U.card+D.opposite.W.card := by
    change n=D.A.card+D.W.card+D.U.card
    omega
  have rev : |(D.opposite.U.card:ℝ)-D.opposite.W.card|≤1 := by rw [abs_sub_comm]; exact balanced
  have ad : (D.A.card:ℝ)≤(n:ℝ)^(2*b) := rel ▸ admissible
  let info := revealed A G₀
  let Q := partiallyRevealed p hp.le hq.le A info initial
  let l := D.InWindow (n:=n) b hs
  let r := D.opposite.InWindow (n:=n) b hs
  have left : 1-runLoss b p n≤prob Q l := D.window_probability hp.le hq.le (Fintype.card_fin n) large ready half rfl hs
    total balanced ad small info initial
  have right : 1-runLoss b p n≤prob Q r := D.opposite.window_probability hp.le hq.le (Fintype.card_fin n) large ready half rfl hs
    opp rev ad small info initial
  have lb : prob Q (fun G => ¬l G)≤runLoss b p n := by rw [prob_compl]; linarith
  have rb : prob Q (fun G => ¬r G)≤runLoss b p n := by rw [prob_compl]; linarith
  apply good_records Q (D.gamma hs (Asymptotics.width b n)) (fun G => l G ∧ r G) EvenDegenerate
    (by positivity : 0≤2*runLoss b p n) comp eps m0 m1
    (fun _ _ eq => D.terminal_fixed hs _ n b eq) (both_runs Q l r lb rb)
  intro G ok live
  exact onCell (Fin n) D (Fintype.card_fin n) allParts hs G info initial ok.1 ok.2 live

/-- Theorem 2.3 with an explicit o(n) window of eligible integer sizes. -/
theorem theorem2_3 {p α : ℝ} (hp : 0<p) (hq : p<1) (ha : 0<α) (half : α<1/2) :
    WindowRecurrence (failure α p hp.le hq.le) (1/2-α) :=
  window_recurrence (by linarith) (by linarith) hp (lt_min hp (sub_pos.mpr hq)) _
    (failure_unit α p hp.le hq.le) (two_run_recurrence hp hq (by linarith) (by linarith) (by ring))

/-- Theorem 6.3, the upper bound uniform over all allowed partial revelations. -/
theorem theorem6_3 {p α : ℝ} (hp : 0<p) (hq : p<1) (ha : 0<α) (half : α<1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, failure α p hp.le hq.le n≤exp (-(C*(n:ℝ)^(1/2-α))) :=
  failure_of_quarter hp hq ha half (quarter_of_window (theorem2_3 hp hq ha half))

/-- Theorem 1.3. The failure probability for the unconditioned G(n,p) is at
most exp(−C n^(1/2−α)) for all sufficiently large n. -/
theorem theorem1_3 {p : ℝ} (hp : 0<p) (hq : p<1) (α : ℝ) (ha : 0<α) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, prob (graphLaw (Fin n) p hp.le hq.le)
      (fun G => ¬EvenDegenerate G)≤exp (-(C*(n:ℝ)^(1/2-α))) :=
  unconditioned_of_quarter hp hq (fun _ a h => quarter_of_window (theorem2_3 hp hq a h)) α ha

end
end EvenDegeneracy
