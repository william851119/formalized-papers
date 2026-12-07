import Oddtown.LowerTensor

namespace Oddtown
open Finset Matrix
open scoped Classical
noncomputable section

theorem innerRank_submatrix {R I J I' J' : Type*} [CommRing R] [Fintype J] [Fintype J']
    (A : Matrix I J R) (e : I' → I) (f : J' → J) : innerRank (A.submatrix e f) ≤ innerRank A := by
  obtain ⟨X,Y,xy⟩ := factorsThrough_innerRank A
  apply factorsThrough_iff.mp
  exact ⟨X.submatrix e id,Y.submatrix id f,congrArg (fun M => M.submatrix e f) xy⟩

theorem innerRank_fromBlocks {R I J : Type*} [CommRing R] [Fintype I] [Fintype J]
    (A : Matrix I I R) (B : Matrix J J R) :
    innerRank (fromBlocks A 0 0 B) ≤ innerRank A + innerRank B := by
  obtain ⟨X,Y,xy⟩ := factorsThrough_innerRank A
  obtain ⟨U,V,uv⟩ := factorsThrough_innerRank B
  have fac := factorsThrough_mul (fromBlocks X 0 0 U) (fromBlocks Y 0 0 V)
  simpa [fromBlocks_multiply,←xy,←uv] using factorsThrough_iff.mp fac

/-- A square Oddtown matrix of the required order, with a common rank budget
in every prime-power component other than the prescribed one. -/
def RankBlock {ℓ : ℕ} (pos : ℓ≠0) (i : ℓ.primeFactors) (n : ℕ) (r : ℝ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) (ZMod ℓ), OddRows A ∧
    ∀ t : ℓ.primeFactors, t≠i → (innerRank (A.map (component pos t)) : ℝ) ≤ r

theorem RankBlock.mono {ℓ n : ℕ} {pos : ℓ≠0} {i : ℓ.primeFactors} {r s : ℝ}
    (h : RankBlock pos i n r) (le : r≤s) : RankBlock pos i n s := by
  obtain ⟨A,good,rank⟩ := h
  exact ⟨A,good,fun t ne => (rank t ne).trans le⟩

theorem RankBlock.identity {ℓ : ℕ} [Nontrivial (ZMod ℓ)]
    (pos : ℓ≠0) (i : ℓ.primeFactors) (n : ℕ) : RankBlock pos i n n := by
  refine ⟨1,⟨?_,?_,?_⟩,?_⟩
  · intro x y; by_cases h : x=y <;> simp [one_apply,h]
  · intro x; simp
  · intro x y ne; simp [one_apply,ne]
  · intro t _; exact_mod_cast (innerRank_width ((1 : Matrix (Fin n) (Fin n) (ZMod ℓ)).map
      (component pos t))).trans_eq (Fintype.card_fin n)

theorem RankBlock.add {ℓ a b : ℕ} {pos : ℓ≠0} {i : ℓ.primeFactors} {r s : ℝ}
    (hA : RankBlock pos i a r) (hB : RankBlock pos i b s) : RankBlock pos i (a+b) (r+s) := by
  obtain ⟨A,ga,ra⟩ := hA
  obtain ⟨B,gb,rb⟩ := hB
  let M := fromBlocks A 0 0 B
  let e : Fin (a+b) ≃ Fin a ⊕ Fin b := finSumFinEquiv.symm
  have gram : M*M.transpose=fromBlocks (A*A.transpose) 0 0 (B*B.transpose) := by
    simp [M,fromBlocks_transpose,fromBlocks_multiply]
  have good : OddRows M := by
    constructor
    · rintro (x|x) (y|y) <;> first | exact ga.binary x y | exact gb.binary x y | exact Or.inl rfl
    · rintro (x|x) <;> rw [gram] <;> first | exact ga.self x | exact gb.self x
    · rintro (x|x) (y|y) ne <;> rw [gram] <;>
        first | exact ga.mixed _ _ (fun h => ne (congrArg _ h))
              | exact gb.mixed _ _ (fun h => ne (congrArg _ h)) | rfl
  refine ⟨M.submatrix e e,⟨(fun x y => good.binary _ _),?_,?_⟩,?_⟩
  · intro x; rw [transpose_submatrix,submatrix_mul_equiv]; exact good.self _
  · intro x y ne; rw [transpose_submatrix,submatrix_mul_equiv]; exact good.mixed _ _ (e.injective.ne ne)
  · intro t ne
    let f := component pos t
    have rank := innerRank_submatrix (M.map f) e e
    change (innerRank ((M.map f).submatrix e e):ℝ) ≤ _
    apply (Nat.cast_le.mpr rank).trans
    have blocks : (M.map f) = fromBlocks (A.map f) 0 0 (B.map f) := by
      ext (x|x) (y|y) <;> simp [M]
    rw [blocks]
    have := innerRank_fromBlocks (A.map f) (B.map f)
    exact (Nat.cast_le.mpr this).trans (by push_cast; exact add_le_add (ra t ne) (rb t ne))

/-- The loss exponent in the scale estimate. -/
def scaleExponent (ω : ℕ) : ℝ := ((ω:ℝ)-2)/((ω:ℝ)-1)

theorem scaleExponent_range {ω : ℕ} (h : 2≤ω) :
    0≤scaleExponent ω ∧ scaleExponent ω<1 := by
  have hh : (2:ℝ)≤ω := by exact_mod_cast h
  unfold scaleExponent
  exact ⟨div_nonneg (by linarith) (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩

def blockCost (ω D : ℕ) (x : ℝ) : ℝ := x ^ scaleExponent ω * log₂ x ^ D

theorem blockCost_mono {ω D : ℕ} (hω : 2≤ω) {x y : ℝ} (hx : 1≤x) (xy : x≤y) :
    blockCost ω D x ≤ blockCost ω D y := by
  have xp : 0<x := by linarith
  have lg : 0≤log₂ x := Real.logb_nonneg (by norm_num) hx
  exact mul_le_mul (Real.rpow_le_rpow xp.le xy (scaleExponent_range hω).1)
    (pow_le_pow_left₀ lg (Real.logb_le_logb_of_le (by norm_num) xp xy) _) (pow_nonneg lg _)
    (Real.rpow_nonneg (by linarith) _)

theorem one_le_blockCost {ω D : ℕ} (hω : 2≤ω) {x : ℝ} (hx : 2≤x) :
    1≤blockCost ω D x := by
  have lg : 1≤log₂ x := by
    unfold log₂
    rw [←Real.logb_self_eq_one (b:=2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (scaleExponent_range hω).1)
    (one_le_pow₀ lg)

/-- Proposition 2.6's geometric filling argument. Each extraction removes at least
a fixed proportion of the current order. The potential log₂(R+1) also covers
the final extraction when the remainder is zero. -/
theorem fill_prescribed_order {ℓ D R₀ : ℕ} [Nontrivial (ZMod ℓ)] (pos : ℓ≠0)
    (hω : 2≤ℓ.primeFactors.card) {c K : ℝ} (hc : 0<c) (hK : 0<K) (ht : 2≤R₀)
    (extract : ∀ (i : ℓ.primeFactors) (r : ℕ), R₀≤r → ∃ d : ℕ, c*r≤d ∧ d≤r ∧
      RankBlock pos i d (K*blockCost ℓ.primeFactors.card D r)) :
    ∃ K' : ℝ, 0<K' ∧ ∀ (i : ℓ.primeFactors) (m : ℕ), 2≤m →
      RankBlock pos i m (K'*blockCost ℓ.primeFactors.card (D+1) m) := by
  let a := min c 1
  have ha : 0<a := lt_min hc zero_lt_one
  have ha1 : a≤1 := min_le_right _ _
  let q := 1-a/2
  have hq : 0<q := by dsimp [q]; linarith
  have hq1 : q<1 := by dsimp [q]; linarith
  let δ := -log₂ q
  have hδ : 0<δ := by
    have := Real.strictMonoOn_logb (b:=2) (by norm_num) hq (show (0:ℝ)<1 by norm_num) hq1
    simpa [δ,log₂] using this
  refine ⟨R₀+2*(K/δ),by positivity,?_⟩
  intro i m hm
  let w := blockCost ℓ.primeFactors.card D m
  have hw : 1≤w := one_le_blockCost hω (by exact_mod_cast hm)
  let L := K*w/δ
  have hl : 0≤L := div_nonneg (mul_nonneg hK.le (by linarith)) hδ.le
  have eq : L*δ=K*w := div_mul_cancel₀ _ hδ.ne'
  have pack (r : ℕ) (rm : r≤m) : RankBlock pos i r (R₀+L*log₂ (r+1)) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases big : R₀≤r
      · obtain ⟨d,size,dr,block⟩ := extract i r big
        have hr : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
        have size' : a*r≤d := (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans size
        have dp : 0<d := by exact_mod_cast (lt_of_lt_of_le (mul_pos ha (by linarith)) size')
        let z := r-d
        have zle : z<r := by dsimp [z]; omega
        have sub : (z:ℝ)=(r:ℝ)-d := Nat.cast_sub dr
        have shrink : (z:ℝ)+1≤q*((r:ℝ)+1) := by
          dsimp [q]; rw [sub]; nlinarith [mul_le_mul_of_nonneg_left hr ha.le]
        have lg := Real.logb_le_logb_of_le (b:=2) (by norm_num)
          (show 0<(z:ℝ)+1 by positivity) shrink
        rw [Real.logb_mul hq.ne' (by positivity)] at lg
        change log₂ (z+1) ≤ log₂ q+log₂ (r+1) at lg
        rw [show log₂ q= -δ by dsimp [δ]; ring] at lg
        have leCost : K*blockCost ℓ.primeFactors.card D r ≤ K*w :=
          mul_le_mul_of_nonneg_left (blockCost_mono hω hr (by exact_mod_cast rm)) hK.le
        have both := block.add (ih z zle (zle.le.trans rm))
        rw [show d+z=r by dsimp [z]; omega] at both
        apply both.mono
        linarith [mul_le_mul_of_nonneg_left lg hl]
      · apply (RankBlock.identity pos i r).mono
        have lg : 0≤log₂ ((r:ℝ)+1) := Real.logb_nonneg (by norm_num) (by linarith [r.cast_nonneg (α:=ℝ)])
        have rr : (r:ℝ)≤R₀ := by exact_mod_cast (show r≤R₀ by omega)
        linarith [mul_nonneg hl lg]
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have m2 : (2:ℝ)≤m := by exact_mod_cast hm
  have gl : 1≤log₂ m := by
    have z := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num : (0:ℝ)<2) m2
    simpa [log₂,Real.logb_self_eq_one (b:=2) (by norm_num)] using z
  have dbl := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity : 0<(m:ℝ)+1)
    (show (m:ℝ)+1≤2*m by linarith)
  rw [Real.logb_mul (by norm_num) mp.ne',Real.logb_self_eq_one (b:=2) (by norm_num)] at dbl
  have lg : log₂ ((m:ℝ)+1)≤2*log₂ m := by change log₂ ((m:ℝ)+1)≤1+log₂ m at dbl; linarith
  have w' : blockCost ℓ.primeFactors.card (D+1) m = w*log₂ m := by
    dsimp only [w,blockCost]; rw [pow_succ]; ring
  have ht' := one_le_blockCost (D:=D+1) hω m2
  apply (pack m le_rfl).mono
  rw [w'] at ht' ⊢
  have bound := mul_le_mul_of_nonneg_left lg hl
  have rez : L*(2*log₂ m)=2*(K/δ)*(w*log₂ m) := by dsimp [L]; ring
  rw [rez] at bound
  nlinarith [mul_le_mul_of_nonneg_left ht' (show 0≤(R₀:ℝ) by positivity)]

end
end Oddtown
