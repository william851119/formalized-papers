import KKEntropy.LinearShadow
import KKEntropy.Shadow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace KKEntropy
open Finset Module
open scoped Classical
noncomputable section

def gaussianNumerator (q : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  ∏ i∈range k, ((q:ℝ)^t-(q:ℝ)^i)

/-- The Gaussian coefficient with a real upper parameter from Theorem 1.3. -/
def gaussianChoose (q : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  gaussianNumerator q t k / LinearSystem.basisCount q k

namespace LinearSystem

theorem basisCount_pos {q : ℕ} (hq : 1<q) (k : ℕ) : 0<basisCount q k := by
  apply Finset.prod_pos
  intro i hi
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (mem_range.mp hi))

private theorem power_compare {q i : ℕ} {t : ℝ} (qpos : 1<q) (r : (i:ℝ)<t) :
    (q:ℝ)^i<(q:ℝ)^t := by
  rw [←Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast qpos) r

private theorem factors {q : ℕ} (hq : 1<q) (t : ℝ) (k : ℕ) :
    (∏ i∈range k, ((q:ℝ)^t-1-((q^i-1:ℕ):ℝ)))=gaussianNumerator q t k := by
  apply prod_congr rfl
  intro i _
  have pos : 1≤q^i := Nat.one_le_pow i q (by omega)
  rw [Nat.cast_sub pos,Nat.cast_pow,Nat.cast_one]
  ring

end LinearSystem
open LinearSystem
/-- Theorem 1.3, over any finite field and finite-dimensional finite ambient space.
Subspace shadow membership uses containment and the required dimension. -/
theorem theorem1_3 {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V] {d : ℕ} (hd : 0<d) (A : Finset (Submodule K V))
    (uniform : ∀ S∈A, finrank K S=d) (t : ℝ) (ht : (d:ℝ)≤t)
    (count : (A.card:ℝ)=gaussianChoose (Fintype.card K) t d) :
    gaussianChoose (Fintype.card K) t (d-1) ≤ ((subspaceShadow A (d-1)).card:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_sub_one]
  let q := Fintype.card K
  have hq : 1<q := Fintype.one_lt_card
  let F := system (K:=K) (V:=V) (k+1)
  have denom (j : ℕ) : 0<(basisCount q j:ℝ) := by exact_mod_cast basisCount_pos hq j
  have last : (k:ℝ)<t := by push_cast at ht; linarith
  have positive : 0<gaussianNumerator q t (k+1) := by
    apply prod_pos
    intro i hi
    have idx : i≤k := Nat.le_of_lt_succ (mem_range.mp hi)
    exact sub_pos.mpr (LinearSystem.power_compare hq (lt_of_le_of_lt (by exact_mod_cast idx) last))
  have fc : ((F.family (blocks A)).card:ℝ)=gaussianNumerator q t (k+1) := by
    rw [family_eq,card_basisUnion A le_rfl uniform,Nat.cast_mul]
    exact (eq_div_iff (denom _).ne').mp count
  have ne : (F.family (blocks A)).Nonempty := by
    apply card_pos.mp
    exact_mod_cast (show 0<((F.family (blocks A)).card:ℝ) by rwa [fc])
  have hlast : ((q^k-1:ℕ):ℝ)≤(q:ℝ)^t-1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),Nat.cast_pow,Nat.cast_one]
    linarith [LinearSystem.power_compare hq last]
  have hh := F.theorem4_4 (blocks A) (Nat.zero_lt_succ _) (blocks_compatible A _)
    (blocks_disjoint A uniform) ne (by simpa [q] using hlast)
    (fc.trans (LinearSystem.factors hq t _).symm)
  change (∏ i∈range k, ((q:ℝ)^t-1-((q^i-1:ℕ):ℝ))) ≤
    ((F.shadow (blocks A) (Nat.le_succ k)).card:ℝ) at hh
  rw [LinearSystem.factors hq,shadow_eq A k uniform,
    card_basisUnion _ (Nat.le_succ k) (fun _ h => (mem_subspaceShadow.mp h).1),Nat.cast_mul] at hh
  exact (div_le_iff₀ (denom k)).mpr hh

end
end KKEntropy
