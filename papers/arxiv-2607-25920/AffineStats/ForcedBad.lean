import AffineStats.Extensions
import AffineStats.Fourier
import AffineStats.Nice
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Paired cosets and complementary hyperplanes in Claim 3.4. -/

open Function Module LinearMap
open scoped BigOperators Classical

namespace AffineStats

local notation "F₂" => ZMod 2

section Parts

variable {E : Type*} [AddCommGroup E] [Module F₂ E] [Fintype E]

private noncomputable instance : Fintype (Dual F₂ E) :=
  Fintype.ofInjective (fun l : Dual F₂ E ↦ (l : E → F₂)) DFunLike.coe_injective

/-- A hyperplane in a part chooses one of the two translates in each fiber. -/
def partCount (M : E → F₂ → ℕ) (l : Dual F₂ E) (b : F₂) : ℕ := ∑ z, M z (l z + b)

theorem partCount_pair (M : E → F₂ → ℕ) (l : Dual F₂ E) :
    partCount M l 0 + partCount M l 1 = ∑ z, (M z 0 + M z 1) := by
  rw [partCount, partCount, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  generalize l z = b
  fin_cases b <;> simp [show (1 : F₂) + 1 = 0 by decide, add_comm]

/-- Off the distinguished line, translation by a form taking the value one at z
matches the two sets of hyperplanes incident with z. -/
private theorem balance_at_nonzero (M : E → F₂ → ℕ) {z : E} (hz : z ≠ 0) :
    (∑ l : Dual F₂ E, (M z (l z) : ℤ)) = ∑ l : Dual F₂ E, (M z (l z + 1) : ℤ) := by
  obtain ⟨u, hu⟩ := Projective.exists_dual_eq_one F₂ hz
  let e : Dual F₂ E ≃ Dual F₂ E := Equiv.addRight u
  have h := e.sum_comp (fun l : Dual F₂ E ↦ (M z (l z) : ℤ))
  symm
  simpa only [e, Equiv.coe_addRight, Pi.add_apply, LinearMap.add_apply, hu] using h

/-- Difference of the two sums of intersection sizes over the complementary halves of a part. -/
theorem partCount_bias (M : E → F₂ → ℕ) :
    (∑ l : Dual F₂ E, (partCount M l 0 : ℤ)) - (∑ l : Dual F₂ E, (partCount M l 1 : ℤ)) =
      Fintype.card (Dual F₂ E) * ((M 0 0 : ℤ) - M 0 1) := by
  classical
  simp only [partCount, Nat.cast_sum, add_zero]
  rw [Finset.sum_comm (f := fun (l : Dual F₂ E) (z : E) ↦ (M z (l z) : ℤ)),
    Finset.sum_comm (f := fun (l : Dual F₂ E) (z : E) ↦ (M z (l z + 1) : ℤ)), ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (0 : E)]
  · simp [mul_sub]
  · intro z _ hz
    exact sub_eq_zero.mpr (balance_at_nonzero M hz)
  · simp

/-- In an ambiguous part with unequal central coset counts, at least two
different affine hyperplanes have intersection size different from s. -/
theorem two_bad_in_part [Nontrivial E] (M : E → F₂ → ℕ) (s : ℕ) (hne : M 0 0 ≠ M 0 1) :
    2 ≤ Nat.card {p : Dual F₂ E × F₂ // partCount M p.1 p.2 ≠ s} := by
  classical
  let Bad := {p : Dual F₂ E × F₂ // partCount M p.1 p.2 ≠ s}
  suffices Nontrivial Bad by
    letI := this
    simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := Bad))
  by_contra! h
  haveI : Subsingleton Bad := h
  have one (p q : Bad) : p.val = q.val := congrArg Subtype.val (Subsingleton.elim p q)
  have first : ∃ l b, partCount M l b ≠ s := by
    by_contra! hall
    have hb := partCount_bias M
    simp only [hall, sub_self] at hb
    have hcard : (Fintype.card (Dual F₂ E) : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have eq := (mul_eq_zero.mp hb.symm).resolve_left hcard
    exact hne (by exact_mod_cast sub_eq_zero.mp eq)
  obtain ⟨l,b,hb⟩ := first
  obtain ⟨l', hl'⟩ := exists_ne l
  have hgood (c : F₂) : partCount M l' c = s := by
    by_contra hbad
    exact hl' (congrArg Prod.fst (one ⟨(l',c), hbad⟩ ⟨(l,b), hb⟩))
  have hp := (partCount_pair M l).trans (partCount_pair M l').symm
  rw [hgood, hgood] at hp
  have complementary : partCount M l (b + 1) ≠ s := by
    fin_cases b <;> simp_all [show (1 : F₂) + 1 = 0 by decide] <;> omega
  have hh : b = b + 1 := congrArg Prod.snd (one ⟨(l,b),hb⟩ ⟨(l,b+1),complementary⟩)
  simp at hh

end Parts

section Graphs

variable {V X E : Type*} [AddCommGroup V] [Module F₂ V] [AddCommGroup X] [Module F₂ X]
  [AddCommGroup E] [Module F₂ E]

/-- The number of points of A in one coset of the original kernel. -/
noncomputable def fiberMass (q : V →ₗ[F₂] X) (A : Set V) (y : X) : ℕ := (A ∩ q ⁻¹' {y}).ncard

theorem eval_projects {π : X →ₗ[F₂] E} (p : AffineSections π) (z : E) :
    π (affineSectionValue p z) = z := by
  simp [affineSectionValue, p.1.property, show π p.2.val = 0 from p.2.property]

theorem equal_sections {π : X →ₗ[F₂] E} (p t : AffineSections π)
    (h : ∀ z, affineSectionValue p z = affineSectionValue t z) : p = t := by
  have h0 : p.2 = t.2 := Subtype.ext (by simpa [affineSectionValue] using h 0)
  apply Prod.ext _ h0
  apply Subtype.ext
  ext z
  exact add_right_cancel (show p.1.val z + t.2.val = t.1.val z + t.2.val by simpa [affineSectionValue, h0] using h z)

/-- Vary the affine graph in the direction of a paired coset. -/
def shiftedSection {π : X →ₗ[F₂] E} (p : AffineSections π) (w : ker π)
    (t : Dual F₂ E × F₂) : AffineSections π :=
  (⟨p.1.val + t.1.smulRight w.val, fun z ↦ by
    simp [p.1.property, show π w.val = 0 from w.property]⟩, p.2 + t.2 • w)

theorem shifted_eval {π : X →ₗ[F₂] E} (p : AffineSections π) (w : ker π)
    (t : Dual F₂ E × F₂) (z : E) :
    affineSectionValue (shiftedSection p w t) z = affineSectionValue p z + (t.1 z + t.2) • w.val := by
  simp [shiftedSection, affineSectionValue, add_smul, add_assoc, add_left_comm, add_comm]

private def shiftPerm {π : X →ₗ[F₂] E} (w : ker π) (t : Dual F₂ E × F₂) :
    Equiv.Perm (AffineSections π) where
  toFun p := shiftedSection p w t
  invFun p := shiftedSection p (-w) t
  left_inv p := equal_sections _ _ (fun z ↦ by simp [shifted_eval])
  right_inv p := equal_sections _ _ (fun z ↦ by simp [shifted_eval])

variable [Finite V] [FiniteDimensional F₂ V] [Fintype E]

/-- The intersection size of the flat with A is the sum of fiber masses along its section. -/
theorem section_inter_ncard (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q)
    {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) (p : AffineSections π) (A : Set V) :
    (((extensionOfSection q π hq hd p).val.val : Set V) ∩ A).ncard =
      ∑ z, fiberMass q A (affineSectionValue p z) := by
  classical
  let S := (((extensionOfSection q π hq hd p).val.val : Set V) ∩ A)
  let proj (v : S) := π (q v.val)
  change Nat.card S = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv proj), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro z _
  change Nat.card {x : S // proj x = z} = Nat.card ↥(A ∩ q ⁻¹' {affineSectionValue p z})
  apply Nat.card_congr
  exact
    { toFun := fun x ↦ ⟨x.val.val, x.val.property.2, by
        change q x.val.val = affineSectionValue p z
        exact ((mem_extensionOfSection ..).mp x.val.property.1).trans (congrArg (affineSectionValue p) x.property)⟩
      invFun := fun x ↦ by
        have hx : q x.val = affineSectionValue p z := x.property.2
        have hz : π (q x.val) = z := (congrArg π hx).trans (eval_projects p z)
        refine ⟨⟨x.val, (mem_extensionOfSection ..).mpr ?_, x.property.1⟩, hz⟩
        rw [hz, hx]
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Counting all translated parts by their parameter or by their resulting flat. -/
private theorem shift_double_count {P T : Type*} [Fintype P] [Fintype T]
    (e : T → Equiv.Perm P) (bad : P → Prop) (hbad : ∀ p, 2 ≤ Nat.card {t : T // bad (e t p)}) :
    Nat.card P * 2 ≤ Nat.card {p : P // bad p} * Nat.card T := by
  classical
  calc
    _ = ∑ _ : P, 2 := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ p : P, Nat.card {t : T // bad (e t p)} := Finset.sum_le_sum fun p _ ↦ hbad p
    _ = Nat.card ({p : P // bad p} × T) := by
      rw [← Nat.card_sigma]
      apply Nat.card_congr
      exact
        { toFun := fun ⟨p,t⟩ ↦ (⟨e t.val p, t.property⟩, t.val)
          invFun := fun ⟨p,t⟩ ↦ ⟨(e t).symm p, ⟨t, by simpa using p.property⟩⟩
          left_inv := fun ⟨p,t⟩ ↦ by
            apply Sigma.ext ((e t).symm_apply_apply p)
            exact (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).mpr rfl
          right_inv := fun ⟨p,t⟩ ↦ by simp }
    _ = _ := Nat.card_prod _ _

theorem bad_extension_incidence [FiniteDimensional F₂ X] [FiniteDimensional F₂ E] [Nontrivial E]
    (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q) (hπ : Surjective π)
    {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π))
    (w : ker π) (A : Set V) (s : ℕ) (hne : ∀ y : ker π, fiberMass q A y.val ≠ fiberMass q A (y.val + w.val)) :
    Nat.card (ExtensionFamily (ker (π.comp q)) (ker q) d) * 2 ≤
      Nat.card {Q : ExtensionFamily (ker (π.comp q)) (ker q) d // ((Q.val.val : Set V) ∩ A).ncard ≠ s} *
        2 ^ (finrank F₂ E + 1) := by
  classical
  letI : Finite X := Finite.of_surjective q hq
  letI : Finite (E →ₗ[F₂] X) := Finite.of_injective (fun f : E →ₗ[F₂] X ↦ (f : E → X)) DFunLike.coe_injective
  letI : Fintype (AffineSections π) := Fintype.ofFinite _
  let e := extensionEquiv q π hq hπ hd
  let bad (p : AffineSections π) := (((e p).val.val : Set V) ∩ A).ncard ≠ s
  have individual (p : AffineSections π) : 2 ≤ Nat.card {t // bad (shiftPerm w t p)} := by
    let M (z : E) (b : F₂) := fiberMass q A (affineSectionValue p z + b • w.val)
    have hM : M 0 0 ≠ M 0 1 := by simpa [M, affineSectionValue] using hne p.2
    change 2 ≤ Nat.card {t : Dual F₂ E × F₂ //
      (((extensionOfSection q π hq hd (shiftedSection p w t)).val.val : Set V) ∩ A).ncard ≠ s}
    simpa only [M, partCount, section_inter_ncard, shifted_eval] using two_bad_in_part M s hM
  have hb := shift_double_count (shiftPerm w) bad individual
  have hcardBad : Nat.card {p // bad p} =
      Nat.card {Q : ExtensionFamily (ker (π.comp q)) (ker q) d // ((Q.val.val : Set V) ∩ A).ncard ≠ s} :=
    Nat.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl)
  have ht : Nat.card (Dual F₂ E × F₂) = 2 ^ (finrank F₂ E + 1) := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := F₂) (V := Dual F₂ E),
      Nat.card_zmod, Subspace.dual_finrank_eq, pow_succ]
  rwa [hcardBad, ht, Nat.card_congr e] at hb

end Graphs

section Canonical

variable {V : Type*} [AddCommGroup V] [Module F₂ V] [Finite V] [FiniteDimensional F₂ V]

omit [Finite V] [FiniteDimensional F₂ V] in
private theorem fiberMass_mkQ (U : Submodule F₂ V) (A : Set V) (x : V) :
    fiberMass U.mkQ A (U.mkQ x) = (A ∩ (AffineSubspace.mk' x U : Set V)).ncard := by
  apply congrArg Set.ncard
  ext y
  change (y ∈ A ∧ U.mkQ y = U.mkQ x) ↔ (y ∈ A ∧ y - x ∈ U)
  exact and_congr_right fun _ ↦ Submodule.Quotient.eq U

/-- Every paired family with unequal central coset counts forces the number
of bad d-flats in Claim 3.4. -/
theorem forced_bad_of_unequal (W U : Submodule F₂ V) (hUW : U ≤ W) {d a : ℕ} (ha : 2 ≤ a)
    (hV : finrank F₂ V = d + a) (hW : finrank F₂ W = d + 1) (hU : finrank F₂ U + a = d + 1)
    (A : Set V) (s : ℕ) (w : W)
    (hne : ∀ x : W, (A ∩ (AffineSubspace.mk' (x : V) U : Set V)).ncard ≠
      (A ∩ (AffineSubspace.mk' ((x : V) + (w : V)) U : Set V)).ncard) :
    2 ^ (a ^ 2 - a + 1) ≤ Nat.card {Q : ExtensionFamily W U d // ((Q.val.val : Set V) ∩ A).ncard ≠ s} := by
  classical
  let π := quotientStep W U hUW
  letI : Finite (V ⧸ W) := Finite.of_surjective W.mkQ W.mkQ_surjective
  letI : Fintype (V ⧸ W) := Fintype.ofFinite _
  have hdE := Submodule.finrank_quotient_add_finrank W
  have hr : finrank F₂ (V ⧸ W) + 1 = a := by omega
  letI : Nontrivial (V ⧸ W) := finrank_pos_iff.mp (show 0 < finrank F₂ (V ⧸ W) by omega)
  let v : ker π := ⟨U.mkQ w, (Submodule.Quotient.mk_eq_zero W).mpr w.property⟩
  have central (y : ker π) : fiberMass U.mkQ A y.val ≠ fiberMass U.mkQ A (y.val + v.val) := by
    obtain ⟨x,hx⟩ := U.mkQ_surjective y.val
    have hwx : W.mkQ x = 0 := (congrArg π hx).trans y.property
    have hxW : x ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hwx
    change fiberMass U.mkQ A y.val ≠ fiberMass U.mkQ A (y.val + U.mkQ w)
    rw [← hx, ← map_add, fiberMass_mkQ, fiberMass_mkQ]
    exact hne ⟨x,hxW⟩
  have hk : finrank F₂ (ker π) = a := (finrank_quotientStep_ker W U hUW).trans (by omega)
  have h := bad_extension_incidence U.mkQ π U.mkQ_surjective (quotientStep_surjective W U hUW)
    (hV.trans (by rw [hk])) v A s central
  have transfer (W' U' : Submodule F₂ V) (h1 : W' = W) (h2 : U' = U) :
      Nat.card {Q : ExtensionFamily W' U' d // ((Q.val.val : Set V) ∩ A).ncard ≠ s} =
      Nat.card {Q : ExtensionFamily W U d // ((Q.val.val : Set V) ∩ A).ncard ≠ s} := by
    subst W'
    subst U'
    rfl
  rw [transfer _ _ (by simp [π]) U.ker_mkQ] at h
  have h' : Nat.card (ExtensionFamily W U d) * 2 ≤
      Nat.card {Q : ExtensionFamily W U d // ((Q.val.val : Set V) ∩ A).ncard ≠ s} * 2 ^ a := by
    simpa only [π, quotientStep_comp, Submodule.ker_mkQ, hr] using h
  rw [card_extensions W U hUW hV hW hU] at h'
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ a) ?_ (by positivity)
  have hsq : a ≤ a ^ 2 := by rw [pow_two]; nlinarith
  rw [← pow_add, show a ^ 2 - a + 1 + a = a ^ 2 + 1 by omega, pow_succ]
  exact h'

omit [Finite V] [FiniteDimensional F₂ V] in
private theorem ambient_cosetCount (W : Submodule F₂ V) (U : Submodule F₂ W) (A : Set V) (x : W) :
    (A ∩ (AffineSubspace.mk' (x : V) (U.map W.subtype) : Set V)).ncard = cosetCount (W.subtype ⁻¹' A) U x := by
  let T := (W.subtype ⁻¹' A ∩ {y : W | y - x ∈ U})
  have heq : W.subtype '' T = A ∩ (AffineSubspace.mk' (x : V) (U.map W.subtype) : Set V) := by
    ext v
    constructor
    · rintro ⟨y,⟨hA,hU⟩,rfl⟩
      exact ⟨hA, ⟨y-x, hU, rfl⟩⟩
    · rintro ⟨hA,y,hy,he⟩
      change (y : V) = v - x at he
      have hv : W.subtype (y+x) = v := by change (y : V) + x = v; rw [he, sub_add_cancel]
      exact ⟨y+x, ⟨by change W.subtype (y+x) ∈ A; rwa [hv], by change y+x-x ∈ U; simpa using hy⟩, hv⟩
  rw [← heq, Set.ncard_image_of_injective T (f := W.subtype) Subtype.val_injective]
  rfl

/-- Claim 3.4 for a plane with just one nonzero Fourier frequency in its support. -/
theorem forced_bad_of_unique (W : Submodule F₂ V) (A : Set V) {a d : ℕ}
    (L : Plane (Dual F₂ W) a) (ha : 2 ≤ a) (hV : finrank F₂ V = d+a) (hW : finrank F₂ W = d+1)
    (s : ℕ) (γ : Dual F₂ W) (hγ : γ ∈ L.val) (hn : γ ≠ 0) (present : γ ∈ fourierSupport (W.subtype ⁻¹' A))
    (unique : ∀ ξ ∈ fourierSupport (W.subtype ⁻¹' A), ξ ∈ L.val → ξ = 0 ∨ ξ = γ) :
    2 ^ (a^2-a+1) ≤ Nat.card {Q : ExtensionFamily W (L.val.dualCoannihilator.map W.subtype) d //
      ((Q.val.val : Set V) ∩ A).ncard ≠ s} := by
  classical
  obtain ⟨w,hw⟩ : ∃ w : W, γ w = 1 := by
    obtain ⟨w,hw⟩ := (DFunLike.ne_iff.mp hn)
    change γ w ≠ 0 at hw
    refine ⟨w, ?_⟩
    generalize γ w = c at hw ⊢
    fin_cases c <;> simp_all
  have hdim : finrank F₂ (L.val.dualCoannihilator.map W.subtype) + a = d + 1 := by
    have hdim' := Subspace.finrank_add_finrank_dualCoannihilator_eq L.val
    rw [L.property, hW] at hdim'
    rw [W.finrank_map_subtype_eq, Nat.add_comm]
    exact hdim'
  apply forced_bad_of_unequal W _ (W.map_subtype_le _) ha hV hW hdim A s w
  intro x
  have h := nice_coset_counts_ne (W.subtype ⁻¹' A) L.val γ hγ hn present (fun ξ hL h0 hne ↦ by
    by_contra bad
    exact (unique ξ bad hL).elim h0 hne) w hw x
  rw [← ambient_cosetCount, ← ambient_cosetCount] at h
  exact h

/-- Claim 3.4 for an actual nice subspace of the Fourier support of A restricted to W. -/
theorem forced_bad (W : Submodule F₂ V) (A : Set V) {a d : ℕ}
    (L : Plane (Dual F₂ W) a) (nice : IsNice (fourierSupport (W.subtype ⁻¹' A)) L.val)
    (ha : 2 ≤ a) (hV : finrank F₂ V = d+a) (hW : finrank F₂ W = d+1) (s : ℕ) :
    2 ^ (a^2-a+1) ≤ Nat.card {Q : ExtensionFamily W (L.val.dualCoannihilator.map W.subtype) d //
      ((Q.val.val : Set V) ∩ A).ncard ≠ s} := by
  obtain ⟨γ, present, hn, hγ, unique⟩ := nice
  exact forced_bad_of_unique W A L ha hV hW s γ hγ hn present unique

end Canonical

end AffineStats
