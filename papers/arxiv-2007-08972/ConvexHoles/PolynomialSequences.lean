import ConvexHoles.RadixCells
import ConvexHoles.PolynomialIndex
import ConvexHoles.BinaryReindex

namespace ConvexHoles
open Finset AlmostNets Polynomial
open scoped Classical
noncomputable section

variable {s : ℕ} {e : Fin s → ℕ} (p : ∀ i, Radix 2 (e i))

/-- The polynomial radical-inverse sequence, with the usual terminating
binary choices at dyadic points. -/
def polynomialExpansion : BinaryExpansion s where
  point n i := (p i).coordinate (indexPolynomial n)
  word m n i := dyadicBin m _ ((p i).coordinate_mem (indexPolynomial n))
  coherent hk n i := dyadicBin_prefix hk _ _
  cube n i := (p i).coordinate_mem _
  encloses m n i := by
    let x := (p i).coordinate (indexPolynomial n)
    have pos : (0:ℝ)<2^m := by positivity
    change ((⌊x*2^m⌋₊:ℕ):ℝ)/2^m≤x ∧ x≤(((⌊x*2^m⌋₊:ℕ)+1:ℕ):ℝ)/2^m
    push_cast
    rw [div_le_iff₀ pos,le_div_iff₀ pos]
    exact ⟨Nat.floor_le (mul_nonneg ((p i).coordinate_mem _).1 pos.le),
      (Nat.lt_floor_add_one _).le⟩

private theorem contains_word (p : Prefix) (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    p.Contains x ↔ (dyadicBin p.len x hx).val=p.addr.val := by
  change (p.addr.val:ℝ)/2^p.len ≤ x ∧ x < (p.addr.val+1:ℝ)/2^p.len ↔ _
  rw [div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  exact (Nat.floor_eq_iff (mul_nonneg hx.1 (by positivity))).symm

private theorem trunc_contains (z : Prefix) {m n : ℕ} (hz : z.len≤m) (i : Fin s) :
    z.Contains ((polynomialExpansion p).trunc m n i) ↔ z.Contains ((p i).coordinate (indexPolynomial n)) := by
  unfold BinaryExpansion.trunc
  rw [word_mem_iff z hz, (polynomialExpansion p).coherent hz,contains_word z _ ((p i).coordinate_mem _)]
  rfl

private theorem same_block_inj (i : Fin s) (unit : e i=1) (a m : ℕ) :
    Set.InjOn ((polynomialExpansion p).trunc m) (digitBlock a m) := by
  intro n hn j hj same
  let r := p i
  have eqval := congrFun same i
  change binaryFraction (dyadicBin m (r.coordinate (indexPolynomial n)) (r.coordinate_mem _)).val m =
    binaryFraction (dyadicBin m (r.coordinate (indexPolynomial j)) (r.coordinate_mem _)).val m at eqval
  simp only [binaryFraction,div_left_inj' (by positivity : (2:ℝ)^m ≠ 0),Nat.cast_inj] at eqval
  have w (n : ℕ) : (dyadicBin m (r.coordinate (indexPolynomial n)) (r.coordinate_mem _)).val =
      r.blockPrefix m (indexPolynomial n) := by
    have h := r.coordinate_prefix m (indexPolynomial n)
    have sc : ((2:ℕ):ℝ)^(e i)=2 := by rw [unit,pow_one]; norm_num
    rw [sc] at h
    exact (Nat.floor_eq_iff (mul_nonneg (r.coordinate_mem _).1 (by positivity))).mpr h
  have prefixEq : r.blockPrefix m (indexPolynomial n)=r.blockPrefix m (indexPolynomial j) :=
    (w n).symm.trans (eqval.trans (w j))
  have dv := (r.blockPrefix_eq_iff m _ _).mp prefixEq
  apply indexPolynomial_injective
  by_contra ne
  have low := degree_le_of_dvd dv (sub_ne_zero.mpr ne)
  have high : (indexPolynomial n-indexPolynomial j).degree < m := by
    have h := degree_sub_le (indexPolynomial n-indexPolynomial (a*2^m)) (indexPolynomial j-indexPolynomial (a*2^m))
    rw [sub_sub_sub_cancel_right] at h
    exact h.trans_lt (max_lt (block_diff_degree hn) (block_diff_degree hj))
  rw [degree_pow, r.degree_poly,unit] at low
  simp only [Nat.cast_one,nsmul_one] at low
  exact (not_lt_of_ge low) high

/-- The binary rational-function-field sequence. A degree-one place ensures
that even the full truncated tuples are distinct within every aligned block. -/
theorem polynomial_sequence (co : Pairwise fun i j => IsCoprime (p i).polynomial (p j).polynomial)
    (unit : ∃ i, e i=1) {t : ℕ} (loss : (∑ i, (e i-1))≤t) :
    ExactSequence (polynomialExpansion p) t := by
  classical
  intro a m hm
  obtain ⟨i,hi⟩ := unit
  have inj := same_block_inj p i hi a m
  refine ⟨hm.le, ?_, by rw [card_image_of_injOn inj, digitBlock_card], ?_⟩
  · intro x hx j
    obtain ⟨n,_,rfl⟩ := mem_image.mp hx
    let w := (polynomialExpansion p).word m n j
    change 0≤binaryFraction w.val m ∧ binaryFraction w.val m<1
    refine ⟨by unfold binaryFraction; positivity,?_⟩
    rw [binaryFraction, div_lt_one (by positivity)]
    exact_mod_cast w.isLt
  · intro z hsum
    have fit (j : Fin s) : (z j).len≤m := by
      have part : (z j).len ≤ ∑ u : Fin s, (z u).len :=
        single_le_sum (f:=fun u : Fin s => (z u).len) (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    rw [filter_image, card_image_of_injOn (inj.mono (filter_subset ..))]
    let S := (digitBlock a m).filter (fun n => ∀ j, (z j).Contains ((polynomialExpansion p).trunc m n j))
    let D := ↥(boundedPolys 2 m)
    let H := indexPolynomial (a*2^m)
    let F := {f : D // ∀ j, (z j).Contains ((p j).coordinate (H+f))}
    let E := blockPolynomial a m
    have test (n : ↥(digitBlock a m)) (j : Fin s) :
        (z j).Contains ((polynomialExpansion p).trunc m n j) ↔ (z j).Contains ((p j).coordinate (H+E n)) := by
      rw [trunc_contains _ _ (fit j)]; simp [E,H]
    let eqv : ↥S ≃ F := {
      toFun := fun x => ⟨E ⟨x.val,(mem_filter.mp x.property).1⟩,
        fun j => (test _ j).mp ((mem_filter.mp x.property).2 j)⟩
      invFun := fun f => ⟨(E.symm f.val).val, mem_filter.mpr ⟨(E.symm f.val).property,
        fun j => (test _ j).mpr (by simpa using f.property j)⟩⟩
      left_inv := by intro x; apply Subtype.ext; simp
      right_inv := by intro f; apply Subtype.ext; simp }
    exact (Fintype.card_coe S).symm.trans ((Fintype.card_congr eqv).trans
      (radix_cell_count p co z H (m:=m) (t:=t) (by omega) loss))

end
end ConvexHoles
