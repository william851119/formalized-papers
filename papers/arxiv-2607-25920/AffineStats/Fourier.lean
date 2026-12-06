import AffineStats.Blocking
import Mathlib.Algebra.Group.AddChar
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Unnormalized real Fourier coefficients on binary vector spaces, §§2.2–3. -/

namespace AffineStats

open Module Function
open scoped BigOperators Classical

private abbrev F₂ := ZMod 2
noncomputable local instance {ι : Type*} [Finite ι] : Fintype ι := Fintype.ofFinite ι

/-- The real binary character t ↦ (−1)^t. -/
def binarySign : AddChar (ZMod 2) ℝ where
  toFun z := if z = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl | rfl
    · simp
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with rfl | rfl
    · simp
    · rw [show (1 : ZMod 2) + 1 = 0 by decide]
      norm_num

theorem binarySign_eq_pow (t : ZMod 2) : binarySign t = (-1 : ℝ)^t.val := by
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t with rfl | rfl <;>
    norm_num [binarySign, show (1 : ZMod 2).val = 1 by decide]

private theorem sign_neg (t : ZMod 2) : binarySign (-t) = binarySign t := by
  simp [binarySign]

variable {H : Type*} [AddCommGroup H] [Module F₂ H] [Finite H]

private instance : Finite (Dual F₂ H) := Finite.of_injective _ (DFunLike.coe_injective
  (F := H →ₗ[F₂] F₂))

/-- Unnormalized real transform over the set of linear functionals H→𝔽₂. -/
noncomputable def fourier (f : H → ℝ) (ξ : Dual F₂ H) : ℝ :=
  ∑ y : H, f y * binarySign (ξ y)

/-- Fourier transform of the indicator function. -/
noncomputable def indicatorFourier (S : Set H) : Dual F₂ H → ℝ :=
  fourier (S.indicator (fun _ => 1))

def fourierSupport (S : Set H) : Set (Dual F₂ H) := Function.support (indicatorFourier S)

noncomputable def cosetCount (S : Set H) (U : Submodule F₂ H) (x : H) : ℕ :=
  (S ∩ {y | y-x ∈ U}).ncard

private theorem character_kernel (U : Submodule F₂ H) (v : H) :
    (∑ ξ : U.dualAnnihilator, binarySign (ξ.val v)) =
      if v ∈ U then (2 : ℝ)^(finrank F₂ H - finrank F₂ U) else 0 := by
  classical
  let ev := (Module.Dual.eval F₂ H v).comp U.dualAnnihilator.subtype
  let χ := binarySign.compAddMonoidHom ev.toAddMonoidHom
  have trivial_iff : χ = 0 ↔ v ∈ U := by
    constructor
    · intro h
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U v).mp
      intro ξ hξ
      have unit := DFunLike.congr_fun h (⟨ξ,hξ⟩ : U.dualAnnihilator)
      change binarySign (ξ v) = 1 at unit
      by_contra hn
      norm_num [binarySign, hn] at unit
    · intro hu
      ext ξ
      change binarySign (ξ.val v) = 1
      rw [(Submodule.mem_dualAnnihilator _).mp ξ.property _ hu, AddChar.map_zero_eq_one]
  change (∑ ξ, χ ξ) = _
  refine (AddChar.sum_eq_ite (A := U.dualAnnihilator) (R := ℝ) χ).trans ?_
  simp only [trivial_iff]
  split_ifs
  · have card := card_cosets (⟨U,rfl⟩ : Plane H (finrank F₂ U))
    rw [Nat.card_congr (Subspace.quotEquivAnnihilator U).toEquiv] at card
    exact_mod_cast (Nat.card_eq_fintype_card.symm.trans card)
  · rfl

private theorem sum_on_coset (f : H → ℝ) (U : Submodule F₂ H) (x : H) :
    (∑ y : H, if y-x ∈ U then f y else 0) = ∑ u : U, f (x+u) := by
  classical
  let g (y : H) := if y-x ∈ U then f y else 0
  change (∑ y, g y) = _
  rw [← Equiv.sum_comp (Equiv.addLeft x) g]
  simp only [g, Equiv.coe_addLeft, add_sub_cancel_left]
  let S := (Finset.univ.filter (fun a : H => a ∈ U))
  simpa [S, Finset.sum_filter] using
    (Finset.sum_subtype S (by simp [S]) (fun y => f (x+y)))

private theorem kernel_inversion (f : H → ℝ) (U : Submodule F₂ H) (x : H) :
    (∑ ξ : U.dualAnnihilator, fourier f ξ.val * binarySign (ξ.val x)) =
      (2:ℝ)^(finrank F₂ H - finrank F₂ U) * (∑ u : U, f (x+u)) := by
  classical
  unfold fourier
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, ← sum_on_coset]
  let c : ℝ := 2 ^ (finrank F₂ H - finrank F₂ U)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = f y * ∑ ξ : U.dualAnnihilator, binarySign (ξ.val (y-x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ _
      rw [sub_eq_add_neg, map_add, AddChar.map_add_eq_mul, map_neg, sign_neg, mul_assoc]
    _ = _ := by rw [character_kernel]; split_ifs <;> ring

/-- The coset Fourier identity in §2.2, normalized by the reciprocal of the
number of characters trivial on U. -/
theorem coset_fourier (f : H → ℝ) (U : Submodule F₂ H) (x : H) :
    (∑ u : U, f (x+u)) = ((2:ℝ)^(finrank F₂ H - finrank F₂ U))⁻¹ *
      ∑ ξ : U.dualAnnihilator, fourier f ξ.val * binarySign (ξ.val x) := by
  rw [kernel_inversion, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

omit [AddCommGroup H] [Module F₂ H] in
private theorem indicator_sum (S : Set H) :
    (∑ x : H, S.indicator (fun _ => (1:ℝ)) x) = S.ncard := by
  classical
  simp only [Set.indicator_apply, Finset.sum_boole, Set.ncard_eq_toFinset_card S]
  congr 2
  ext x
  simp
  rfl

theorem indicatorFourier_zero (S : Set H) : indicatorFourier S 0 = S.ncard := by
  classical
  simpa [indicatorFourier, fourier] using indicator_sum S

private theorem indicator_coset (S : Set H) (U : Submodule F₂ H) (x : H) :
    (∑ u : U, S.indicator (fun _ => (1:ℝ)) (x+u)) = cosetCount S U x := by
  rw [← sum_on_coset, cosetCount, ← indicator_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_setOf_eq]
  split_ifs <;> simp_all

/-- The unnormalized Fourier sum on a dual subspace L is its cardinality
times the number of points of S on the translate of its annihilator. -/
theorem cosetCount_transform (S : Set H) (L : Submodule F₂ (Dual F₂ H)) (x : H) :
    (2:ℝ)^(finrank F₂ L) * cosetCount S L.dualCoannihilator x =
      ∑ ξ : L, indicatorFourier S ξ.val * binarySign (ξ.val x) := by
  let f := S.indicator (fun _ => (1:ℝ))
  let U := L.dualCoannihilator
  have dims := Subspace.finrank_add_finrank_dualCoannihilator_eq L
  have dim : finrank F₂ H - finrank F₂ U = finrank F₂ L := by dsimp [U]; omega
  have shift := kernel_inversion f U x
  rw [dim, show (∑ u : U, f (x+u)) = (cosetCount S U x : ℝ) from indicator_coset S U x] at shift
  refine shift.symm.trans ?_
  let sumOn (M : Submodule F₂ (Dual F₂ H)) := ∑ ξ : M, indicatorFourier S ξ.val * binarySign (ξ.val x)
  exact congrArg sumOn (Subspace.dualCoannihilator_dualAnnihilator_eq (W := L))

/-- The 2-adic support bound from §2.2. The exponent is the valuation of the
actual cardinality of S at two. -/
theorem fourier_support_lower (S : Set H) (hs : S.Nonempty) :
    2^(finrank F₂ H - padicValNat 2 S.ncard) ≤ (fourierSupport S).ncard := by
  classical
  let r := padicValNat 2 S.ncard
  let D := fourierSupport S \ {0}
  have pos : 0 < S.ncard := hs.ncard_pos
  have has_zero : 0 ∈ fourierSupport S := by
    change indicatorFourier S 0 ≠ 0
    rw [indicatorFourier_zero]
    exact_mod_cast pos.ne'
  have blocks (L : Submodule F₂ (Dual F₂ H)) (dim : finrank F₂ L = r+1) :
      ∃ ξ ∈ D, ξ ∈ L := by
    by_contra! miss
    have vanishes (ξ : L) (hn : ξ ≠ 0) : indicatorFourier S ξ.val = 0 := by
      by_contra h
      have hD : ξ.val ∈ D := ⟨h, fun hzero => hn (Subtype.ext hzero)⟩
      exact miss _ hD ξ.property
    have h := cosetCount_transform S L 0
    rw [dim, Finset.sum_eq_single (0 : L)] at h
    · simp only [Submodule.coe_zero, indicatorFourier_zero, LinearMap.zero_apply,
        AddChar.map_zero_eq_one, mul_one] at h
      have divides : 2^(r+1) ∣ S.ncard :=
        ⟨cosetCount S L.dualCoannihilator 0, by exact_mod_cast h.symm⟩
      have maximal := Nat.pow_succ_factorization_not_dvd pos.ne' Nat.prime_two
      rw [Nat.factorization_def _ Nat.prime_two] at maximal
      exact maximal divides
    · intro ξ _ hn
      simp [vanishes ξ hn]
    · simp
  have h := bose_burton D (by simp [D]) r blocks
  have card : D.ncard + 1 = (fourierSupport S).ncard :=
    Set.ncard_diff_singleton_add_one has_zero
  rw [Subspace.dual_finrank_eq] at h
  change 2^(finrank F₂ H-r)-1 ≤ D.ncard at h
  change 2^(finrank F₂ H-r) ≤ _
  omega

/-- On a nice L only the constant and γ Fourier coefficients contribute. -/
theorem cosetCount_of_nice (S : Set H) (L : Submodule F₂ (Dual F₂ H)) (γ : Dual F₂ H)
    (hL : γ ∈ L) (hn : γ ≠ 0)
    (vanish : ∀ ξ ∈ L, ξ ≠ 0 → ξ ≠ γ → indicatorFourier S ξ = 0) (x : H) :
    (2:ℝ)^finrank F₂ L * cosetCount S L.dualCoannihilator x =
      S.ncard + indicatorFourier S γ * binarySign (γ x) := by
  classical
  rw [cosetCount_transform]
  let g : L := ⟨γ,hL⟩
  have hg : g ≠ 0 := fun eq => hn (congrArg Subtype.val eq)
  let F (ξ : L) := indicatorFourier S ξ.val * binarySign (ξ.val x)
  have trunc : ∑ ξ ∈ ({0,g} : Finset L), F ξ = ∑ ξ : L, F ξ := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro ξ _ outside
    have hnz : ξ.val ≠ 0 := fun eq => outside (by simp [show ξ = 0 from Subtype.ext eq])
    have hng : ξ.val ≠ γ := fun eq => outside (by simp [show ξ = g from Subtype.ext eq])
    simp [F, vanish _ ξ.property hnz hng]
  change ∑ ξ : L, F ξ = _
  rw [← trunc]
  simp [F, Ne.symm hg, indicatorFourier_zero, g]

/-- Translating by w with γ(w)=1 flips the sign of the single nonzero
frequency of the nice subspace. This is (unequal-cosets) in §3. -/
theorem nice_coset_counts_ne (S : Set H) (L : Submodule F₂ (Dual F₂ H)) (γ : Dual F₂ H)
    (hL : γ ∈ L) (hn : γ ≠ 0) (present : indicatorFourier S γ ≠ 0)
    (vanish : ∀ ξ ∈ L, ξ ≠ 0 → ξ ≠ γ → indicatorFourier S ξ = 0)
    (w : H) (flip : γ w = 1) (x : H) :
    cosetCount S L.dualCoannihilator x ≠ cosetCount S L.dualCoannihilator (x+w) := by
  intro same
  have a := cosetCount_of_nice S L γ hL hn vanish x
  have b := cosetCount_of_nice S L γ hL hn vanish (x+w)
  have sign : binarySign (γ (x+w)) = -binarySign (γ x) := by
    simp [map_add, AddChar.map_add_eq_mul, flip, show binarySign 1 = -1 by norm_num [binarySign]]
  have unit : binarySign (γ x) ≠ 0 := by
    change (if γ x = 0 then (1:ℝ) else -1) ≠ 0
    split_ifs <;> norm_num
  rw [same] at a
  rw [sign, mul_neg] at b
  exact (mul_ne_zero present unit) (by linarith)

end AffineStats
