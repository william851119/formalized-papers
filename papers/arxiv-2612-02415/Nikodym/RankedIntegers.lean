import Nikodym.RankedBlocks
import Nikodym.IntegerPaley
import Mathlib.Data.Nat.Log

/-! Lifting ranked blocks to square-difference-free subsets of every sufficiently
long interval. This is the integer-order mechanism in Krachun, arXiv:2608.01325, Lemma 4. -/

namespace Nikodym.SquareFreeConstruction

theorem RankedBlock.integer_set {q H c : ℕ} (A : RankedBlock q H (Fin c)) :
    ∃ I : Set ℤ, SquareDifferenceFree I ∧ (∀ x ∈ I, 1 ≤ x ∧ x ≤ (q^2*H:ℕ)) ∧ I.ncard = c := by
  let n (a : Fin c) := q^2*(A.height a).val+(A.val a).val
  have bound (a : Fin c) : n a < q^2*H := by
    calc
      _ < q^2*(A.height a).val + q^2 := Nat.add_lt_add_left (A.val a).isLt _
      _ = q^2*((A.height a).val+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (A.height a).isLt
  have modv (a : Fin c) : n a ≡ (A.val a).val [MOD q^2] := Nat.ModEq.modulus_mul_add
  let f (a : Fin c) : ℤ := (n a:ℤ)+1
  have inj : Function.Injective f := by
    intro a b eq
    have num : n a = n b := by unfold f at eq; omega
    apply A.val_injective
    exact Fin.ext (((modv a).symm.trans (num ▸ modv b)).eq_of_lt_of_lt (A.val a).isLt (A.val b).isLt)
  refine ⟨Set.range f,?_,?_,by rw [Set.ncard_range_of_injective inj,Nat.card_fin]⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ⟨z,hz⟩
    change (n a:ℤ)+1-((n b:ℤ)+1) = z*z at hz
    have eq : n b + z.natAbs^2 = n a := by
      have h : (n b:ℤ)+(z.natAbs:ℤ)^2 = n a := by
        rw [Int.natCast_natAbs,sq_abs]
        linarith
      exact_mod_cast h
    have step := (((modv b).symm.add_right (z.natAbs^2)).trans (eq ▸ modv a))
    rcases A.descending b a z.natAbs step with rfl|lt
    · rfl
    · have bad : n a < n b := by
        calc
          _ < q^2*(A.height a).val+q^2 := Nat.add_lt_add_left (A.val a).isLt _
          _ = q^2*((A.height a).val+1) := by ring
          _ ≤ q^2*(A.height b).val := Nat.mul_le_mul_left _ lt
          _ ≤ _ := Nat.le_add_right ..
      omega
  · rintro _ ⟨a,rfl⟩
    change 1 ≤ (n a:ℤ)+1 ∧ (n a:ℤ)+1 ≤ ((q^2*H:ℕ):ℤ)
    exact ⟨by omega,by exact_mod_cast (bound a : n a + 1 ≤ q^2*H)⟩

/-- A strict integral inequality on a single modular block implies the exponent
three quarters, with leading constant one, throughout the sufficiently large intervals. -/
theorem large_integer_sets_of_block {q H c : ℕ} (A : RankedBlock q H (Fin c))
    (base : 1 < q^2*H) (gap : (q^2*H)^3 < c^4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ I : Set ℤ, SquareDifferenceFree I ∧
      (∀ x ∈ I, 1 ≤ x ∧ x ≤ (N:ℤ)) ∧ (N:ℝ)^(3/(4:ℝ)) ≤ I.ncard := by
  let B := q^2*H
  have b0 : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < q^2*H)
  have ratio : 1 < (c:ℝ)^4/(B:ℝ)^3 := (one_lt_div (by positivity)).mpr (by exact_mod_cast gap)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((B:ℝ)^3) ratio
  refine ⟨B^k,fun N hN ↦ ?_⟩
  let L := Nat.log B N
  have Lbig : k ≤ L := Nat.le_log_of_pow_le base hN
  have nz : N ≠ 0 := ((pow_pos (show 0 < B from by unfold B; omega) k).trans_le hN).ne'
  have room : B^L ≤ N := Nat.pow_log_le_self _ nz
  have upper : N ≤ B^(L+1) := (Nat.lt_pow_succ_log_self base N).le
  obtain ⟨I,free,interval,card⟩ := (A.power L).integer_set
  have radius : (q^L)^2*H^L = B^L := by
    unfold B
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm L 2]
  refine ⟨I,free,fun x hx ↦ ⟨(interval x hx).1,(interval x hx).2.trans (by exact_mod_cast radius ▸ room)⟩,?_⟩
  have scaled := hk.le.trans (pow_le_pow_right₀ ratio.le Lbig)
  rw [div_pow, le_div_iff₀ (by positivity)] at scaled
  have natgap : B^3*(B^3)^L ≤ (c^4)^L := by exact_mod_cast scaled
  have third : N^3 ≤ (c^L)^4 := calc
    _ ≤ (B^(L+1))^3 := Nat.pow_le_pow_left upper 3
    _ = B^3*(B^3)^L := by
      rw [← pow_mul B (L+1) 3,← pow_mul B 3 L,← pow_add]
      congr 1
      ring
    _ ≤ _ := by simpa only [← pow_mul,Nat.mul_comm 4 L] using natgap
  rw [card,Nat.cast_pow]
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),show (3/(4:ℝ))*(4:ℕ) = 3 by norm_num,
    show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast]
  exact_mod_cast third

end Nikodym.SquareFreeConstruction
