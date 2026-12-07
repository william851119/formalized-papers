import ConvexHoles.DiscreteParent

namespace ConvexHoles.Tower
open WithZero
open scoped WithZero
noncomputable section

variable {K : Type*} [Field K] {v w : Valuation K ℤᵐ⁰}

private theorem le_uniformizer_of_lt_one {a : ℤᵐ⁰} (h : a < 1) :
    a ≤ exp (-1:ℤ) := by
  by_cases z : a=0
  · simp [z]
  rw [←exp_log z] at h ⊢
  rw [←exp_zero (M:=ℤ),exp_lt_exp] at h
  exact exp_le_exp.mpr (by omega)

/-- Surjective integral-valued normalizations of the same place agree.
In particular the normalization coming from a series embedding agrees
with the adic normalization of its valuation ring. -/
theorem normalized_valuation_unique (hv : Function.Surjective v) (hw : Function.Surjective w)
    (same : v.valuationSubring=w.valuationSubring) : v=w := by
  have equiv := (Valuation.isEquiv_iff_valuationSubring v w).mpr same
  obtain ⟨p,hp⟩ := hv (exp (-1:ℤ))
  obtain ⟨q,hq⟩ := hw (exp (-1:ℤ))
  have below : exp (-1:ℤ) < 1 := by rw [←exp_zero (M:=ℤ),exp_lt_exp]; decide
  have psmall : w p < 1 := equiv.lt_one_iff_lt_one.mp (hp ▸ below)
  have qsmall : v q < 1 := equiv.lt_one_iff_lt_one.mpr (hq ▸ below)
  have wval : w p=exp (-1:ℤ) := le_antisymm (le_uniformizer_of_lt_one psmall)
    (hq ▸ (equiv q p).mp ((le_uniformizer_of_lt_one qsmall).trans_eq hp.symm))
  ext x
  by_cases z : x=0
  · simp [z]
  let n := -(log (v x))
  have vp : v (p^n)=v x := by
    rw [map_zpow₀,hp,←exp_zsmul,Int.zsmul_eq_mul,show n*(-1)=log (v x) by dsimp [n]; ring,
      exp_log (show v x≠0 by simpa using z)]
  exact vp.symm.trans (by rw [←equiv.val_eq.mp vp,map_zpow₀,map_zpow₀,hp,wval])

theorem valuation_power_of_uniformizer {p : K} (hp : v p=exp (-1:ℤ))
    (same : v.valuationSubring=w.valuationSubring) {e : ℕ} (positive : 0<e)
    (ord : w p=exp (-(e:ℤ))) (x : K) : w x=(v x)^e := by
  by_cases z : x=0
  · simp [z,zero_pow positive.ne']
  let n := -(log (v x))
  have vp : v (p^n)=v x := by
    rw [map_zpow₀,hp,←exp_zsmul,Int.zsmul_eq_mul,show n*(-1)=log (v x) by dsimp [n]; ring,
      exp_log (show v x≠0 by simpa using z)]
  have eqv := (Valuation.isEquiv_iff_valuationSubring v w).mpr same
  rw [←eqv.val_eq.mp vp,←vp,map_zpow₀,map_zpow₀,ord,hp,←exp_zsmul,←exp_zsmul,←exp_nsmul]
  congr 1
  simp [Int.zsmul_eq_mul,nsmul_eq_mul,mul_comm]

end
end ConvexHoles.Tower
