import Kakeya.ZeroPolynomial
import Kakeya.SelectedLines
import Kakeya.CountComparison
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Sum the pointwise jet constraints over K and take the leading count as
the multiplicity parameter tends to infinity. -/

namespace Kakeya
noncomputable section
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- At a point the target includes the low jet once, and the high conditions
once for each of the selected directions through that point. -/
abbrev JetTarget (F : Type*) [Field F] {n : ℕ} (q r R : ℕ) (B : Finset (Fin n → F)) :=
  (↥(boundedExponents (n+1) (R-1)) → F) × ((↥B × ↥(highIndices n q r R)) → F)

theorem global_index_count (K : Set (Fin (n+1) → F)) (hK : IsAlmostKakeya K)
    (k : ℕ) (hk : 0 < k)
    (data : ∀ (_p : Fin (n+1) → F) (B : Finset (Fin n → F)),
      Poly (Fin (n+1)) F →ₗ[F] JetTarget F (Fintype.card F) (Fintype.card F*k) ((2*Fintype.card F-1)*k) B)
    (vanishes : ∀ p B f, data p B f=0 → ∀ b ∈ B, ∀ a t, linePoint a (Fin.cons 1 b) t = p →
      VanishesAlong (Fintype.card F) (Fintype.card F*k) ((2*Fintype.card F-1)*k) a b t f) :
    (testIndices n (Fintype.card F) (Fintype.card F*k)).card ≤
      K.ncard*(((2*Fintype.card F-1)*k+n).choose (n+1)) +
      (Fintype.card F)^(n+1)*(highIndices n (Fintype.card F) (Fintype.card F*k) ((2*Fintype.card F-1)*k)).card := by
  classical
  let q := Fintype.card F
  let r := q*k
  let R := (2*q-1)*k
  have qpos : 0 < q := Fintype.card_pos
  have hr : 0 < r := Nat.mul_pos qpos hk
  have hp : 0 < R := Nat.mul_pos (by omega) hk
  choose base contains using hK
  let B (p : K) := selectedDirections base p.val
  let φ : testSpace F n q r →ₗ[F] ((p : K) → JetTarget F q r R (B p)) :=
    LinearMap.pi fun p ↦ (data p.val (B p)).comp (testSpace F n q r).subtype
  have inj : Function.Injective φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f zero
    apply Subtype.ext
    apply zero_polynomial r R hr (by dsimp [r,R,q]; ring) base f.val f.property
    intro b t
    let p : K := ⟨_,contains b t⟩
    have mem : b ∈ B p := (mem_selectedDirections ..).mpr ⟨t,rfl⟩
    exact vanishes p.val (B p) f.val (congrFun zero p) b mem (base b) t rfl
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  rw [testSpace_finrank,Module.finrank_pi_fintype] at rank
  have localDim (p : K) : Module.finrank F (JetTarget F q r R (B p)) =
      (R+n).choose (n+1)+(B p).card*(highIndices n q r R).card := by
    rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_coe,Fintype.card_prod,card_boundedExponents,show R-1+(n+1)=R+n by omega]
  simp_rw [localDim] at rank
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul] at rank
  have mass : ∑ p : K, (B p).card = q^(n+1) := sum_selectedDirections K base contains
  rw [mass] at rank
  change _ ≤ Nat.card K * _ + _
  simpa only [Nat.card_eq_fintype_card] using rank

/-- Integer form of Theorems 1 and 1′. -/
theorem global_count_to_bound (K : Set (Fin (n+1) → F)) (counts : ∀ k : ℕ, 0<k →
    (testIndices n (Fintype.card F) (Fintype.card F*k)).card ≤
      K.ncard*(((2*Fintype.card F-1)*k+n).choose (n+1)) +
      (Fintype.card F)^(n+1)*(highIndices n (Fintype.card F) (Fintype.card F*k) ((2*Fintype.card F-1)*k)).card) :
    Fintype.card F^(2*n+1) ≤ K.ncard*(2*Fintype.card F-1)^n :=
  density_from_index_counts (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance) counts

/-- The density constant in the notation of the manuscript. -/
theorem cardinal_to_real_bound (q m n : ℕ) (hq : 1 < q) (bound : q^(2*n+1) ≤ m*(2*q-1)^n) :
    (q:ℝ)^(n+1)/(2-1/(q:ℝ))^n ≤ m := by
  have qp : (0:ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  have qp' : (1:ℝ) < q := by exact_mod_cast hq
  have eq : (2:ℝ) - 1/(q:ℝ) = (2*q-1)/q := by field_simp
  have den : (0:ℝ) < 2*q-1 := by linarith
  have cast : (q:ℝ)^(2*n+1) ≤ m*(2*(q:ℝ)-1)^n := by
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2*q),
      Nat.cast_ofNat,Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr bound
  rw [eq,div_pow,div_div_eq_mul_div,div_le_iff₀ (pow_pos den n)]
  simpa only [← pow_add,show n+1+n=2*n+1 by omega] using cast

end
end Kakeya
