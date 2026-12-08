import EvenDegeneracy.GoodPair
import EvenDegeneracy.Stars.PairedComparison
import EvenDegeneracy.RemovalTailWindow

namespace EvenDegeneracy.OrderedBlocks.Plan
open Finset Real Random Asymptotics Recurrence UW Stars CliquePowers.Entropy Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (D : Plan V)

theorem histories (hs : 0<s) (η : ℕ) {G H : SimpleGraph V}
    (eq : D.gamma hs η G=D.gamma hs η H) :
    (D.experiment hs).run G=(D.experiment hs).run H ∧
    (D.opposite.experiment hs).run G=(D.opposite.experiment hs).run H :=
  D.same_histories hs (congrArg Prod.fst ((D.gamma_iff ..).mp eq))

theorem terminal_fixed (hs : 0<s) (η n : ℕ) (b : ℝ) {G H : SimpleGraph V} (eq : D.gamma hs η G=D.gamma hs η H) :
    (D.InWindow (n:=n) b hs G ∧ D.opposite.InWindow (n:=n) b hs G) ↔ (D.InWindow (n:=n) b hs H ∧ D.opposite.InWindow (n:=n) b hs H) := by
  obtain ⟨l,r⟩ := D.histories hs η eq
  exact and_congr (D.window_fixed hs l) (D.opposite.window_fixed hs r)

theorem gamma_initial (hs : 0<s) (η : ℕ) (G H : SimpleGraph V) (ok : Succeeds ((D.experiment hs).run G))
    (op : Succeeds ((D.opposite.experiment hs).run G)) (same : D.gamma hs η G=D.gamma hs η H) :
    revealed D.A G=revealed D.A H := by
  have en (K : SimpleGraph V) : decode (encode K)=K := (edgeCoordinates V).right_inv K
  have h := initial_revelation_determined (D.opposite.sideRun s hs G op).side (D.sideRun s hs G ok).side
    D.uw D.au D.aw η ((D.gamma_fixed_iff hs η G H ok op).mp same)
  simpa only [en] using h

omit [Fintype V] in
theorem cover_targets (cover : ∀v,v∈D.A ∨ v∈D.U ∨ v∈D.W) (v : V) (off : v∉D.W) : v∈D.targets := by
  simpa [targets] using (show v∈D.A ∨ v∈D.U by rcases cover v with a|u|w <;> tauto)

theorem terminal_cell {p α b : ℝ} (hp : 0<p) (hq : p<1) (hb : 0<b) (half : b<1/2) (rel : 1-2*α=2*b) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V] [LinearOrder V] (D : Plan V)
      (_ : Fintype.card V=n) (_ : ∀v,v∈D.A ∨ v∈D.U ∨ v∈D.W)
      (hs : 0<Asymptotics.blocks b n) (G : SimpleGraph V)
      (info : SimpleGraph D.A × (D.A → Bit) × Bit)
      (initial : 0<prob (graphLaw V p hp.le hq.le) (fun H => revealed D.A H=info)),
      let Q := partiallyRevealed p hp.le hq.le D.A info initial
      let Γ := D.gamma hs (Asymptotics.width b n)
      D.InWindow (n:=n) b hs G → D.opposite.InWindow (n:=n) b hs G →
      ∀ live : 0<prob Q (fun H => Γ H=Γ G),
        (1-comparisonLoss b (pStar p) n)*(1-((sizeWindow n (window b n)).sup' (window_nonempty b n)
        (failure α p hp.le hq.le))^2) ≤ prob (condition Q (fun H => Γ H=Γ G) live) EvenDegenerate := by
  have star : 0<pStar p := lt_min hp (sub_pos.mpr hq)
  obtain ⟨K,kpos,absorbed⟩ := loss_absorbed hb half hp star
  filter_upwards [eventually_ready hb half,rectangle_size hb half star,absorbed,
    (width_grows hb half).eventually (proposition5_5 hp hq)] with n ready rect tiny pair V _ _ D size cover hs G info initial
  dsimp only
  rintro ⟨ok,deletC,keepC⟩ ⟨op,deletB,keepB⟩ live
  let η := Asymptotics.width b n
  let B := D.opposite.sideRun _ hs G op
  let C := D.sideRun _ hs G ok
  have compatible : revealed D.A G=info := by
    by_contra diff
    have no (H : SimpleGraph V) : ¬(D.gamma hs η H=D.gamma hs η G ∧ revealed D.A H=info) :=
      fun h => diff ((D.gamma_initial hs η G H ok op h.1.symm).trans h.2)
    change 0<prob (condition _ _ initial) _ at live
    rw [prob_condition] at live
    simp [prob,no,η] at live
  subst info
  obtain ⟨sB,eB,rB,aB⟩ := D.opposite.comparison_sizes G hb half ready size rfl hs op deletB keepB
  obtain ⟨sC,eC,rC,aC⟩ := D.comparison_sizes G hb half ready size rfl hs ok deletC keepC
  have close := pair V D hs G ok op sB sC eB eC rB rC (size ▸ rect.1)
  have cover' : ∀v,v∈D.opposite.A ∨ v∈D.opposite.U ∨ v∈D.opposite.W := by
    intro v; change v∈D.A ∨ v∈D.W ∨ v∈D.U; have := cover v; tauto
  have small : comparisonLoss b (pStar p) n≤1 := by
    have run : 0≤runLoss b p n := by unfold runLoss; positivity
    have one : exp (-(K*(n:ℝ)^b))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg kpos.le (rpow_nonneg (Nat.cast_nonneg n) b)))
    linarith
  exact successful_cell B C hp hq η G _ _ live small rfl rfl (D.opposite.cover_targets cover') (D.cover_targets cover)
    (fun H eq => (D.histories hs η eq).2) (fun H eq => (D.histories hs η eq).1)
    (rel ▸ aB) (rel ▸ aC) (remnant_window B size keepB) (remnant_window C size keepC) close

end
end EvenDegeneracy.OrderedBlocks.Plan
