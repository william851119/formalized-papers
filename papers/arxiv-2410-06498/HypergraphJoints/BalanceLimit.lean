import HypergraphJoints.BalanceFinite
import TightJoints.Varieties.Hilbert

namespace HypergraphJoints.Pattern.Configuration
open Finset Filter Real Function
open scoped Classical Topology
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] [Nonempty P] {H : Pattern d r}
    {L : Fin r → Type*} [∀ i,Fintype (L i)] (C : Configuration K H P L)

/-- Lemma 4.6. A common subsequence of positive degrees and handicaps balances
the minimum over all witnessing tuples while respecting every flat capacity. -/
theorem lemma4_6 (tag : P→ℕ) (inj : Injective tag) (σ : H.Edge→ℝ) (sp : ∀e,0<σ e)
    (W : P→ℝ) (wp : ∀p,0<W p) (conn : C.Connected) :
    ∃ (n : ℕ→ℕ) (a : ℕ→P→ℤ) (b : P→(i : Fin r)→L i→ℝ) (lam : ℝ),
      Tendsto n atTop atTop ∧ (∀s,0<n s) ∧
      (∀ p i l,Tendsto (fun s => (C.rankCount tag (a s) (n s) p i l:ℝ)/(n s:ℝ)^(H.dim i)) atTop (𝓝 (b p i l))) ∧
      0≤lam ∧ (∀ p i l,0≤b p i l) ∧ (∀ p i l,C.point p∉C.flat i l → b p i l=0) ∧
      (∀p,C.minProduct σ p (fun z => b p z.1 z.2)=lam*W p) ∧
      (∀i l,(∑ p,b p i l)≤((H.dim i).factorial:ℝ)⁻¹) := by
  let ε (m : ℕ) : ℝ := 1/((m:ℝ)+1)
  have ep (m) : 0<ε m := by dsimp [ε]; positivity
  have pick (m : ℕ) : ∃ n : ℕ, m≤n ∧ ∃a : P→ℤ, ∀ p q,
      C.score σ W q (ε m) (C.fraction tag a (n+1) q) ≤
      C.score σ W p (ε m) (C.fraction tag a (n+1) p)+(Fintype.card P:ℝ)*ε m := by
    obtain ⟨N,tail⟩ := eventually_atTop.mp (C.finite_balance tag inj sp W wp conn (ep m) (ep m))
    exact ⟨max m N,le_max_left ..,tail _ (le_max_right ..)⟩
  choose n ge a optimal using pick
  let x (m : ℕ) (z : P × (Σ i,L i)) := C.fraction tag (a m) (n m+1) z.1 z.2
  have box (m) : x m∈Set.Icc (0 : P × (Σ i,L i)→ℝ) (fun _=>1) :=
    ⟨fun z => (C.fraction_mem tag inj _ _ z.1).1 z.2,fun z => (C.fraction_mem tag inj _ _ z.1).2 z.2⟩
  obtain ⟨z,hz,φ,increasing,lim⟩ := isCompact_Icc.tendsto_subseq box
  let y (p : P) (j : Σi,L i) := z (p,j)
  let b (p : P) (i : Fin r) (l : L i) := scaled (H:=H) (y p) ⟨i,l⟩
  let N (m : ℕ) := n (φ m)+1
  let A (m : ℕ) := a (φ m)
  have ncv : Tendsto (fun m => n (φ m)) atTop atTop := (tendsto_atTop_mono ge tendsto_id).comp increasing.tendsto_atTop
  have Ncv : Tendsto N atTop atTop := tendsto_atTop_mono (fun m => Nat.le_succ (n (φ m))) ncv
  have epcv : Tendsto (fun m => ε (φ m)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp increasing.tendsto_atTop
  have xc (p : P) (j : Σi,L i) : Tendsto (fun m => C.fraction tag (A m) (N m) p j) atTop (𝓝 (y p j)) :=
    tendsto_pi_nhds.mp lim (p,j)
  have obj (p : P) : Tendsto (fun m => C.score σ W p (ε (φ m)) (C.fraction tag (A m) (N m) p)) atTop
      (𝓝 (C.minProduct σ p (scaled (H:=H) (y p))/W p)) := by
    have h := ((C.score_continuous (fun e => (sp e).le) W p).tendsto (0,y p)).comp
      (epcv.prodMk_nhds (tendsto_pi_nhds.mpr (xc p)))
    simpa only [Function.comp_def,score,zero_mul,add_zero,mul_one] using h
  have tail := epcv.const_mul (Fintype.card P:ℝ)
  rw [mul_zero] at tail
  have pair (p q : P) : C.minProduct σ q (scaled (H:=H) (y q))/W q ≤ C.minProduct σ p (scaled (H:=H) (y p))/W p := by
    have right := (obj p).add tail
    rw [add_zero] at right
    exact le_of_tendsto_of_tendsto' (obj q) right (fun m => optimal (φ m) p q)
  let p₀ := Classical.arbitrary P
  let lam := C.minProduct σ p₀ (scaled (H:=H) (y p₀))/W p₀
  have bnn (p i l) : 0≤b p i l := div_nonneg (hz.1 (p,⟨i,l⟩)) (by positivity)
  have bn (p i l) : Tendsto (fun m => (C.rankCount tag (A m) (N m) p i l:ℝ)/(N m:ℝ)^(H.dim i))
      atTop (𝓝 (b p i l)) := by
    let k := H.dim i
    have cv := (TightJoints.Varieties.choose_scale k (1+k)).comp ncv
    have norm : Tendsto (fun m => (capacity (H:=H) (N m) i:ℝ)/(N m:ℝ)^k) atTop (𝓝 (1/(k.factorial:ℝ))) := by
      simpa [Function.comp_def,N,capacity,k,Nat.add_assoc] using cv
    have product := (xc p ⟨i,l⟩).mul norm
    rw [mul_one_div] at product
    apply product.congr
    intro m
    have pos : (0:ℝ)<capacity (H:=H) (N m) i := Nat.cast_pos.mpr (capacity_pos _ _)
    dsimp only [fraction]
    field_simp
    rfl
  refine ⟨N,A,b,lam,Ncv,fun _ => Nat.zero_lt_succ _,bn,
    div_nonneg (C.minProduct_nonneg σ p₀ (fun j => bnn p₀ j.1 j.2)) (wp p₀).le,bnn,?_,?_,?_⟩
  · intro p i l off
    exact tendsto_nhds_unique (bn p i l) (by simp [C.rankCount_off _ _ _ _ _ _ off])
  · intro p
    exact (div_eq_iff (wp p).ne').mp ((pair p₀ p).antisymm (pair p p₀))
  · intro i l
    have col (m : ℕ) : (∑p,C.fraction tag (A m) (N m) p ⟨i,l⟩)≤1 := by
      unfold fraction
      rw [←sum_div,←Nat.cast_sum,C.ranks_sum tag inj]
      split
      · exact (div_self (Nat.cast_pos.mpr (capacity_pos (H:=H) (N m) i)).ne').le
      · simp
    have sumle := le_of_tendsto_of_tendsto' (tendsto_finsetSum _ (fun p _ => xc p ⟨i,l⟩)) tendsto_const_nhds col
    change (∑p,y p ⟨i,l⟩/((H.dim i).factorial:ℝ))≤_
    rw [←sum_div,←one_div]
    exact div_le_div_of_nonneg_right sumle (by positivity)

end
end HypergraphJoints.Pattern.Configuration
