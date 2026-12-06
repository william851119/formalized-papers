import Kakeya.Main

/-! The intermediate restriction bound by the sum of the actual local codimensions. -/

namespace Kakeya
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

theorem global_codimension_chain (K : Set (Fin (n+1) → F))
    (r R : ℕ) (hr : 0<r) (hR : r≤R) (scale : Fintype.card F*R=(2*Fintype.card F-1)*r)
    (base : (Fin n → F) → Fin (n+1) → F) (contains : ∀ b t, linePoint (base b) (Fin.cons 1 b) t ∈ K) :
    let W := fun (p : K) ↦ pointSpace (Fintype.card F) r R p.val (selectedDirections base p.val)
    Module.finrank F (testSpace F n (Fintype.card F) r) ≤
        Module.finrank F (Poly (Fin (n+1)) F ⧸ ⨅ p : K, W p) ∧
      Module.finrank F (Poly (Fin (n+1)) F ⧸ ⨅ p : K, W p) ≤
      ∑ p : K, Module.finrank F (Poly (Fin (n+1)) F ⧸
        W p) := by
  classical
  let q := Fintype.card F
  let B (p : K) := selectedDirections base p.val
  let W (p : K) := pointSpace q r R p.val (B p)
  haveI (p : K) : Module.Finite F (Poly (Fin (n+1)) F ⧸ W p) := by
    let L := pointData q r R p.val (B p)
    have sub : L.ker ≤ W p := fun f h ↦ (mem_pointSpace ..).mpr (pointData_conditions hr hR f h)
    haveI : Module.Finite F (Poly (Fin (n+1)) F ⧸ L.ker) := Module.Finite.equiv L.quotKerEquivRange.symm
    exact Module.Finite.of_surjective (Submodule.factor sub) (Submodule.factor_surjective sub)
  let φ : testSpace F n q r →ₗ[F] ((p : K) → Poly (Fin (n+1)) F ⧸ W p) :=
    LinearMap.pi fun p ↦ (W p).mkQ.comp (testSpace F n q r).subtype
  have inj : Function.Injective φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Subtype.ext
    apply zero_polynomial r R hr scale base f.val f.property
    intro b t
    let p : K := ⟨_,contains b t⟩
    have mem : b ∈ B p := (mem_selectedDirections ..).mpr ⟨t,rfl⟩
    have vanish : f.val ∈ W p := (Submodule.Quotient.mk_eq_zero _).mp (congrFun hf p)
    exact (vanishesAlong_iff ..).mpr ((mem_pointSpace ..).mp vanish b mem)
  let ψ := LinearMap.pi fun p : K ↦ (W p).mkQ
  have ker : ψ.ker = ⨅ p : K, W p := by simp only [ψ,LinearMap.ker_pi,Submodule.ker_mkQ]
  let φ' := ψ.rangeRestrict.comp (testSpace F n q r).subtype
  have inj' : Function.Injective φ' := fun _ _ eq ↦ inj (congrArg Subtype.val eq)
  have left := LinearMap.finrank_le_finrank_of_injective inj'
  have right := Submodule.finrank_le ψ.range
  rw [Module.finrank_pi_fintype] at right
  rw [← ψ.quotKerEquivRange.finrank_eq,ker] at left right
  exact ⟨left,right⟩

/-- The normalized leading-coefficient inequality displayed before Theorem 1′. -/
theorem rank_leading_comparison (K : Set (Fin (n+1) → F)) (hK : IsAlmostKakeya K) :
    let q : ℝ := Fintype.card F
    (n+1:ℝ)*(1-1/q)*q^(n+1)+q^(n+1) ≤
      (K.ncard:ℝ)*(2-1/q)^(n+1)+q^(n+1)*n*(1-1/q) := by
  let q : ℝ := Fintype.card F
  have qp : 0<q := by dsimp [q]; positivity
  have q1 : 1<q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial F)
  have hd : 0 < 2-1/q := by
    have h := (div_lt_iff₀ qp).mpr (show 1 < 2*q by linarith)
    linarith
  have bound : q^(n+1) ≤ (K.ncard:ℝ)*(2-1/q)^n :=
    (div_le_iff₀ (pow_pos hd n)).mp (almost_kakeya_bound K hK)
  have mul := mul_le_mul_of_nonneg_right bound hd.le
  change (n+1:ℝ)*(1-1/q)*q^(n+1)+q^(n+1) ≤
    (K.ncard:ℝ)*(2-1/q)^(n+1)+q^(n+1)*n*(1-1/q)
  rw [pow_succ (2-1/q)]
  nlinarith only [mul]

end
end Kakeya
