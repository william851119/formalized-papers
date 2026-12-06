import AffineStats.Rank
import AffineStats.Cosets
import AffineStats.Fibers

/-! The finite parallel-flat lower construction in §2.1. -/

namespace AffineStats

open Module Function

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

private abbrev GoodCosets (π : V →ₗ[ZMod 2] W) (d : ℕ) :=
  (U : FullRankPlanes π d) × (V ⧸ U.val.val)

private def forgetDirection (π : V →ₗ[ZMod 2] W) (d : ℕ) (q : GoodCosets π d) :
    (U : Plane V d) × (V ⧸ U.val) := ⟨q.1.val, q.2⟩

private theorem forgetDirection_injective (π : V →ₗ[ZMod 2] W) (d : ℕ) :
    Injective (forgetDirection π d) := by
  rintro ⟨⟨U,hu⟩,u⟩ ⟨⟨Y,hy⟩,y⟩ h
  have same : U = Y := congrArg Sigma.fst h
  subst Y
  have hq : u = y := eq_of_heq (Sigma.mk.inj h).2
  subst y
  rfl

private theorem good_flats_ge [Finite V] [Finite W] (π : V →ₗ[ZMod 2] W)
    (T : Set W) {d k : ℕ} (hkd : k ≤ d) (hw : finrank (ZMod 2) W = d-k) :
    2^(finrank (ZMod 2) V - d) * Nat.card (FullRankPlanes π d) ≤
      Nat.card {F : Flat V d // ((F.val : Set V) ∩ π ⁻¹' T).ncard = T.ncard * 2^k} := by
  classical
  let pack (p : GoodCosets π d) := cosetFlat p.1.val p.2
  have hdir (p : GoodCosets π d) : (pack p).val.direction = p.1.val.val :=
    AffineSubspace.direction_mk' _ _
  have target (p : GoodCosets π d) : (((pack p).val : Set V) ∩ π ⁻¹' T).ncard = T.ncard * 2^k :=
    flat_inter_preimage_ncard π (pack p).val T (pack p).property.1 hkd (pack p).property.2 hw
      ((hdir p).symm ▸ p.1.property)
  let f (p : GoodCosets π d) : {F : Flat V d // ((F.val : Set V) ∩ π ⁻¹' T).ncard = T.ncard * 2^k} :=
    ⟨pack p, target p⟩
  have inj : Injective f := by
    intro p q h
    exact forgetDirection_injective π d ((flatCosetEquiv d).injective (congrArg Subtype.val h))
  have h := Nat.card_le_card_of_injective f inj
  letI : Fintype (FullRankPlanes π d) := Fintype.ofFinite _
  letI (U : FullRankPlanes π d) : Finite (V ⧸ U.val.val) :=
    Finite.of_surjective U.val.val.mkQ U.val.val.mkQ_surjective
  change Nat.card ((U : FullRankPlanes π d) × (V ⧸ U.val.val)) ≤ _ at h
  rw [Nat.card_sigma] at h
  simpa [card_cosets, Nat.card_eq_fintype_card, Nat.mul_comm] using h

/-- Take A to be the inverse image of T. Every coset of a full-rank direction
meets A in exactly |T|2^k points, giving the uniform lower bound for this A. -/
theorem flatDensity_projection_lower [Finite V] [Finite W]
    (π : V →ₗ[ZMod 2] W) (onto : Surjective π) (T : Set W)
    {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (hv : finrank (ZMod 2) V = n) (hw : finrank (ZMod 2) W = d-k) :
    (2 : ℝ)^((d-k)*(n-d)) * gaussian (n-d+k) k / gaussian n d ≤
      flatDensity d (T.ncard * 2^k) (π ⁻¹' T) := by
  rw [← uniform_rank_probability π onto hkd hdn hv hw, flatDensity, card_flats, hv, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = (2^ (n-d) * (Nat.card (FullRankPlanes π d) : ℝ)) /
        (2^ (n-d) * (Nat.card (Plane V d) : ℝ)) :=
      (mul_div_mul_left _ _ (by positivity : (2:ℝ)^(n-d) ≠ 0)).symm
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := good_flats_ge π T hkd hw
      rw [hv] at h
      exact_mod_cast h

/-- The finite bound in §2.1. The construction works for every number of
fibers j up to the cardinality of the target. -/
theorem lambdaFinite_lower {n d k j : ℕ} (hkd : k ≤ d) (hdn : d ≤ n) (hj : j ≤ 2^(d-k)) :
    (2 : ℝ)^((d-k)*(n-d)) * gaussian (n-d+k) k / gaussian n d ≤
      lambdaFinite n d (j*2^k) := by
  classical
  let inc : Fin (d-k) → Fin n := Fin.castLE (by omega)
  have inj : Injective inc := by
    intro a b eq
    exact Fin.ext (congrArg (fun i : Fin n => i.val) eq)
  let π : Space n →ₗ[ZMod 2] Space (d-k) := LinearMap.pi fun i => LinearMap.proj (inc i)
  have onto : Surjective π := by
    intro w
    refine ⟨Function.extend inc w (fun _ => 0), funext (fun i => ?_)⟩
    change Function.extend inc w (fun _ => 0) (inc i) = w i
    exact inj.extend_apply w (fun _ => 0) i
  have sz : j ≤ (Finset.univ : Finset (Space (d-k))).card := by
    simpa [Space, Fintype.card_pi_const, ZMod.card] using hj
  obtain ⟨t,_,ht⟩ := Finset.exists_subset_card_eq sz
  let T : Set (Space (d-k)) := t
  have hT : T.ncard = j := (Set.ncard_coe_finset _).trans ht
  have bound := flatDensity_projection_lower π onto T hkd hdn
    (Module.finrank_fin_fun (R := ZMod 2)) (Module.finrank_fin_fun (R := ZMod 2))
  rw [hT] at bound
  exact bound.trans (flatDensity_le_lambdaFinite n d _ _)

end AffineStats
