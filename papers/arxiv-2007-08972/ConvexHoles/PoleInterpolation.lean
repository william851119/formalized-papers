import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Data.Finset.Card

namespace ConvexHoles
open Finset Submodule
open scoped Classical
noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [FiniteDimensional K A]

/-- Span in the target jet algebra of the pole-order basis elements
of weight strictly below n. Gap positions may be filled with zero. -/
def poleSpan (K : Type*) [Field K] {A : Type*} [AddCommGroup A] [Module K A]
    (v : ℕ → A) (n : ℕ) : Submodule K A := span K (v '' Set.Iio n)

omit [FiniteDimensional K A] in
private theorem span_mono (v : ℕ → A) {k n : ℕ} (h : k≤n) :
    poleSpan K v k ≤ poleSpan K v n :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

omit [FiniteDimensional K A] in
private theorem mem_stage (v : ℕ → A) {k n : ℕ} (h : k<n) :
    v k ∈ poleSpan K v n := subset_span ⟨k,h,rfl⟩

private theorem jumps_le_rank (v : ℕ → A) (n : ℕ) :
    ((range n).filter (fun j => v j ∉ poleSpan K v j)).card ≤ Module.finrank K (poleSpan K v n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one,filter_insert]
    have le := span_mono (K:=K) v (Nat.le_succ n)
    split_ifs with old
    · exact ih.trans (Submodule.finrank_mono le)
    · rw [card_insert_of_notMem (by simp)]
      have strict : poleSpan K v n < poleSpan K v (n+1) := lt_of_le_of_ne le (by
        intro eq; exact old (eq ▸ mem_stage v (Nat.lt_succ_self n)))
      exact ih.trans_lt (Submodule.finrank_lt_finrank_of_lt strict)

omit [FiniteDimensional K A] in
/-- Products by a basis element of nongap order l shift the pole filtration by l. -/
theorem poleSpan_mul (v : ℕ → A) (gaps : Finset ℕ)
    (zero_gap : ∀ j∈gaps, v j=0)
    (monic : ∀ i j, i∉gaps → j∉gaps → v i*v j-v (i+j) ∈ poleSpan K v (i+j))
    {k l : ℕ} (hl : l∉gaps) {x : A} (hx : x∈poleSpan K v k) :
    x*v l ∈ poleSpan K v (k+l) := by
  let W := poleSpan K v
  induction hx using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨i,hi,rfl⟩ := hb
    by_cases gi : i∈gaps
    · simp [zero_gap i gi]
    · have lt : i+l<k+l := Nat.add_lt_add_right hi _
      have z := (span_mono (K:=K) v lt.le) (monic i l gi hl)
      have vmem := mem_stage (K:=K) v lt
      exact (W (k+l)).sub_mem_iff_left vmem |>.mp z
  | zero => simp
  | add x y _ _ hx hy => simpa [add_mul] using (W (k+l)).add_mem hx hy
  | smul c x _ hx => simpa [smul_mul_assoc] using (W (k+l)).smul_mem c hx

/-- A finite-dimensional quotient of a one-point function ring is generated
by pole orders below L+2g. Here L is the dimension of the quotient, g the
number of gap orders, and multiplication preserves the leading pole order.
This is the interpolation estimate needed by the binary digital construction. -/
theorem pole_interpolation (v : ℕ → A) (gaps : Finset ℕ)
    (zero_gap : ∀ j∈gaps, v j=0)
    (monic : ∀ i j, i∉gaps → j∉gaps → v i*v j-v (i+j) ∈ poleSpan K v (i+j))
    (full : span K (Set.range v)=⊤) :
    poleSpan K v (Module.finrank K A+2*gaps.card)=⊤ := by
  classical
  let W := poleSpan K v
  have freshBound (n : ℕ) (fresh : v n ∉ W n) : n < Module.finrank K A+2*gaps.card := by
    let F := (range (n+1)).filter (fun j => v j ∉ W j)
    let mirror := gaps.image (fun j => n-j)
    have subset : range (n+1) ⊆ F ∪ (gaps ∪ mirror) := by
      intro j hj
      by_cases gj : j∈gaps
      · exact mem_union_right _ (mem_union_left _ gj)
      by_cases gi : n-j∈gaps
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨n-j,gi,by
          have := mem_range.mp hj; omega⟩))
      apply mem_union_left
      apply mem_filter.mpr
      refine ⟨hj,fun old => fresh ?_⟩
      have e : j+(n-j)=n := by have := mem_range.mp hj; omega
      have z := monic j (n-j) gj gi
      have prod := poleSpan_mul v gaps zero_gap monic gi old
      rw [e] at z prod
      exact (W n).sub_mem_iff_right prod |>.mp z
    have u := (card_le_card subset).trans (card_union_le ..)
    have v0 := (card_union_le gaps mirror).trans (Nat.add_le_add_left (card_image_le) gaps.card)
    have fc : F.card ≤ Module.finrank K A := (jumps_le_rank v (n+1)).trans (Submodule.finrank_le _)
    rw [card_range] at u
    omega
  apply top_unique
  rw [←full,span_le]
  rintro _ ⟨j,rfl⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < Module.finrank K A+2*gaps.card
    · exact mem_stage _ hj
    · have old : v j∈W j := by by_contra f; exact hj (freshBound j f)
      apply (show W j ≤ W (Module.finrank K A+2*gaps.card) from ?_) old
      apply span_le.mpr
      rintro _ ⟨k,hkj,rfl⟩
      exact ih k hkj

end
end ConvexHoles
