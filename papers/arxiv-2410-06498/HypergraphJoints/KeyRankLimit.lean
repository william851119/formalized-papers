import HypergraphJoints.ProjectionRanks
import HypergraphJoints.JetProjection
import HypergraphJoints.BalanceLimit
import HypergraphJoints.Allocation
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

namespace HypergraphJoints.Pattern.Configuration
open Finset Real Filter Function
open scoped Classical Topology
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] [Nonempty P]
    {H : Pattern d r} {L : Fin r→Type*} (C : Configuration K H P L)
    {w : H.Edge→ℝ} (hw : H.Covers w) (hd : 0<d)
include hw hd

/-- Apply Lemmas 4.7 and 4.8 to a fixed witnessing tuple at every joint. -/
theorem rank_projection_bound (T : P→H.Tuple L) (forms : ∀p,H.Forms L C.flat (C.point p) (T p))
    (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (hn : 0<n) :
    ((n+d).choose d:ℝ)/((n:ℝ)+1)^d ≤
      ∑p,∏e,( (C.rankCount tag a n p e.1 (T p e):ℝ)/(n:ℝ)^(H.dim e.1))^(w e/(H.total w-1)) := by
  obtain ⟨G,D,count,size,proj⟩:=C.projection_ranks T forms tag a n
  have den : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have exponent (e : H.Edge) : 0≤w e/(H.total w-1) := div_nonneg (hw.nonneg e) (sub_pos.mpr (H.one_lt_total hw hd)).le
  calc
    _ ≤ (∑p,((G p).card:ℝ))/((n:ℝ)+1)^d := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast count
    _ = _ := sum_div ..
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      apply (H.lemma4_7 hw hd n (G p) (D p) (proj p)).trans
      apply prod_le_prod (fun _ _=>rpow_nonneg (by positivity) _)
      intro e _
      rw [size p e]
      apply rpow_le_rpow (by positivity) _ (exponent e)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos den _) (pow_le_pow_left₀ den.le (by linarith) _)

/-- Passing to the common subsequence in Lemma 4.6 preserves the ambient
polynomial dimension bound for the selected local rank limits. -/
theorem rank_limit_lower (T : P→H.Tuple L) (forms : ∀p,H.Forms L C.flat (C.point p) (T p))
    (tag : P→ℕ) (n : ℕ→ℕ) (a : ℕ→P→ℤ) (b : P→(i : Fin r)→L i→ℝ)
    (cv : Tendsto n atTop atTop) (hn : ∀s,0<n s)
    (lim : ∀p i l,Tendsto (fun s=>(C.rankCount tag (a s) (n s) p i l:ℝ)/(n s:ℝ)^(H.dim i))
      atTop (𝓝 (b p i l))) :
    (d.factorial:ℝ)⁻¹ ≤ ∑p,∏e,(b p e.1 (T p e))^(w e/(H.total w-1)) := by
  have den := (sub_pos.mpr (H.one_lt_total hw hd)).le
  have left := (TightJoints.Varieties.choose_scale d d).comp cv
  have right := tendsto_finsetSum (univ : Finset P) (fun p _=>
    tendsto_finsetProd (univ : Finset H.Edge) (fun e _=>
      ((continuous_rpow_const (div_nonneg (hw.nonneg e) den)).tendsto _).comp (lim p e.1 (T p e))))
  simpa only [one_div] using le_of_tendsto_of_tendsto' left right
    (fun s=>C.rank_projection_bound hw hd T forms tag (a s) (n s) (hn s))

variable [∀i,Fintype (L i)]

/-- For a connected configuration with positive weights, the minimizing tuples
in the limiting allocation force the common factor in Lemma 4.6 to be ≥ 1. -/
theorem connected_allocation (conn : C.Connected) (wp : ∀e,0<w e)
    (W : P→ℝ) (positive : ∀p,0<W p) (mass : ∑p,W p≤(d.factorial:ℝ)⁻¹) :
    ∃b,Allocates C w W b := by
  let tag (p : P) := ((Fintype.equivFin P) p).val
  have inj : Injective tag := Fin.val_injective.comp (Fintype.equivFin P).injective
  let σ (e : H.Edge) := w e/(H.total w-1)
  have den := sub_pos.mpr (H.one_lt_total hw hd)
  obtain ⟨n,a,b,lam,cv,hn,lim,nn,bnn,off,minimum,flat⟩ :=
    C.lemma4_6 tag inj σ (fun e=>div_pos (wp e) den) W positive conn
  choose T attains using (fun p=>C.exists_minProduct σ p (fun z=>b p z.1 z.2))
  have bound := C.rank_limit_lower hw hd (fun p=>(T p).val) (fun p=>(T p).property) tag n a b cv hn lim
  change _ ≤ ∑p,∏e,(b p e.1 ((T p).val e))^σ e at bound
  simp_rw [←attains,minimum] at bound
  rw [←mul_sum] at bound
  have totalpos := sum_pos (s:=univ) (fun p _=>positive p) univ_nonempty
  have big : 1≤lam := by nlinarith only [bound,mass,totalpos]
  refine ⟨b,bnn,off,?_,flat⟩
  intro p U forms
  have any := (C.minProduct_le σ p (fun z=>b p z.1 z.2) ⟨U,forms⟩)
  rw [minimum] at any
  apply (by simpa only [one_mul] using mul_le_mul_of_nonneg_right big (positive p).le :
    W p≤lam*W p).trans (any.trans_eq ?_)
  rw [←Real.finsetProd_rpow _ _ (fun e _=>rpow_nonneg (bnn p e.1 (U e)) _)]
  apply prod_congr rfl
  intro e _
  rw [←rpow_mul (bnn p e.1 (U e)),mul_one_div]

end
end HypergraphJoints.Pattern.Configuration
