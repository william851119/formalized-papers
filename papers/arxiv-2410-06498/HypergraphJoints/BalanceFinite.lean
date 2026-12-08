import HypergraphJoints.BalanceObjective
import HypergraphJoints.BalanceRanks
import HypergraphJoints.RankContinuity

namespace HypergraphJoints.Pattern.Configuration
open Finset Filter Real Function
open KKEntropy.Questions.FlatCounts.Balance (lower)
open scoped Classical Topology
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r → Type*} [∀ i,Fintype (L i)] (C : Configuration K H P L)

private theorem score_change (tag : P→ℕ) (inj : Injective tag) {σ : H.Edge→ℝ}
    (sp : ∀e,0<σ e) (W : P→ℝ) (t : ℝ) {ε : ℝ} (ep : 0<ε) : ∀ᶠ n : ℕ in atTop,
    ∀ (a : P→ℤ) (S : Finset P) (p : P), C.score σ W p t (C.fraction tag (lower a S 1) (n+1) p) ≤
    C.score σ W p t (C.fraction tag a (n+1) p) + ε := by
  have per (p : P) : ∀ᶠ n : ℕ in atTop, ∀ a S, C.score σ W p t (C.fraction tag (lower a S 1) (n+1) p) ≤
      C.score σ W p t (C.fraction tag a (n+1) p)+ε := by
    let box := Set.Icc (0 : (Σi,L i)→ℝ) (fun _=>1)
    have into : Continuous (fun x : (Σ i,L i)→ℝ => (t,x)) := continuous_const.prodMk continuous_id
    have full := C.score_continuous (fun e => (sp e).le) W p
    have cont := full.comp into
    have uc : UniformContinuousOn (C.score σ W p t) box := isCompact_Icc.uniformContinuousOn_of_continuous cont.continuousOn
    obtain ⟨δ,dp,control⟩ := Metric.uniformContinuousOn_iff.mp uc ε ep
    filter_upwards [C.fraction_change tag δ dp] with n hn a S
    have close : dist (C.fraction tag (lower a S 1) (n+1) p) (C.fraction tag a (n+1) p)<δ :=
      (dist_pi_lt_iff dp).mpr (fun z => by rw [Real.dist_eq]; exact hn a S p z.1 z.2)
    have h := control _ (C.fraction_mem tag inj _ _ _) _ (C.fraction_mem tag inj _ _ _) close
    rw [Real.dist_eq,abs_lt] at h
    linarith only [h.2]
  filter_upwards [Filter.eventually_all.mpr per] with n hn a S p
  exact hn p a S

/-- Finite-degree balancing from Lemmas 4.1–4.4. The descending list is minimized.
The positive perturbation enforces strict decrease of a secondary rank whenever needed. -/
theorem finite_balance (tag : P→ℕ) (inj : Injective tag) {σ : H.Edge→ℝ} (sp : ∀e,0<σ e)
    (W : P→ℝ) (wp : ∀p,0<W p) (conn : C.Connected) {t ε : ℝ} (tp : 0<t) (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∃ a : P→ℤ, ∀ p q,
      C.score σ W q t (C.fraction tag a (n+1) q) ≤
      C.score σ W p t (C.fraction tag a (n+1) p) + (Fintype.card P:ℝ)*ε := by
  filter_upwards [C.score_change tag inj sp W t ep] with n step
  let cap (z : Σi,L i) := capacity (H:=H) (n+1) z.1
  let b (a : P→ℤ) (p : P) (z : Σi,L i) := C.rankCount tag a (n+1) p z.1 z.2
  let scale (u : (Σi,L i)→ℕ) (z : Σi,L i) : ℝ := (u z:ℝ) / cap z
  let F (p : P) (u : (Σi,L i)→ℕ) := C.score σ W p t (scale u)
  have cp (z : Σi,L i) : (0:ℝ)<cap z := Nat.cast_pos.mpr (capacity_pos _ _)
  have nn (u) : 0≤scale u := fun z => div_nonneg (Nat.cast_nonneg _) (cp z).le
  have mono : Monotone scale := fun u v le z => div_le_div_of_nonneg_right (Nat.cast_le.mpr (le z)) (cp z).le
  let enc (a p) (z : Σi,L i) : Fin (cap z+1) :=
    ⟨b a p z,Nat.lt_succ_of_le (C.rank_capacity tag inj a (n+1) p z.1 z.2)⟩
  let values := univ.image fun z : P × ((j : Σi,L i)→Fin (cap j+1)) => F z.1 (fun j => (z.2 j).val)
  apply TightJoints.Varieties.weighted_handicap b F values
    (fun a p => mem_image.mpr ⟨(p,enc a p),mem_univ _,rfl⟩)
    (fun a p => C.score_nonneg σ W p (wp p).le tp.le (nn _))
    (fun p u _ le => C.score_mono (fun e => (sp e).le) W p (wp p).le tp.le (nn u) (mono le)) ep.le
    (fun a S p yes z => C.ranks_high tag a _ S yes z.1 z.2)
    (fun a S p no z => C.ranks_low tag a _ S no z.1 z.2) (fun a S p _ => step a S p)
  · intro a S p yes pos same
    have le : b (lower a S 1) p ≤ b a p := fun z => C.ranks_high tag a _ S yes z.1 z.2
    have eq := C.score_rigid (fun e => (sp e).le) W p (wp p) tp (nn _) (mono le) pos same
    funext z
    exact Nat.cast_injective (R:=ℝ) ((div_left_inj' (cp z).ne').mp (congrFun eq z))
  · intro a S z
    exact (C.ranks_sum tag inj (lower a S 1) (n+1) z.1 z.2).trans (C.ranks_sum tag inj a (n+1) z.1 z.2).symm
  · intro a S live proper
    obtain ⟨p,yes,q,no,z,uz,vz⟩ := conn S live proper
    obtain ⟨s,van⟩ := C.ranks_exhaust tag a (n+1) S yes no z.1 z.2 (uz.incident C) (vz.incident C)
    refine ⟨s,p,yes,?_⟩
    have zero : scaled (H:=H) (scale (b (lower a S s) p)) z=0 := by simp [scaled,scale,b,van]
    have allnn : 0≤scaled (H:=H) (scale (b (lower a S s) p)) := fun j => div_nonneg (nn _ j) (by positivity)
    simp [F,score,C.minProduct_zero sp p uz allnn zero]

end
end HypergraphJoints.Pattern.Configuration
