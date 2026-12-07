import ConvexHoles.PoleInterpolation

namespace ConvexHoles
open Finset Submodule
open scoped Classical
noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- A nongap order n below the dimension minus the number of gaps gives a new basis vector. -/
theorem pole_separation (v : ℕ → A) (gaps : Finset ℕ)
    (zero_gap : ∀ j∈gaps, v j=0)
    (monic : ∀ i j, i∉gaps → j∉gaps → v i*v j-v (i+j) ∈ poleSpan K v (i+j))
    (full : span K (Set.range v)=⊤) {n : ℕ} (hn : n∉gaps)
    (small : n+gaps.card < Module.finrank K A) : v n ∉ poleSpan K v n := by
  intro old
  let W := range n ∪ gaps.image (n+·)
  let S := W.image v
  have all (j : ℕ) : v j ∈ span K (S:Set A) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases earlier : j<n
      · exact subset_span (mem_image_of_mem v (mem_union_left _ (mem_range.mpr earlier)) : v j ∈ S)
      have add : n+(j-n)=j := by omega
      by_cases gap : j-n∈gaps
      · exact subset_span (mem_image_of_mem v (mem_union_right _ (mem_image.mpr ⟨j-n,gap,add⟩)) : v j∈S)
      have m := monic n (j-n) hn gap
      have p := poleSpan_mul v gaps zero_gap monic gap old
      rw [add] at m p
      have already := ((poleSpan K v j).sub_mem_iff_right p).mp m
      apply (show poleSpan K v j ≤ span K (S:Set A) from ?_) already
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact ih i hi
  have t : span K (S:Set A)=⊤ := by
    apply top_unique
    rw [←full,span_le]
    rintro _ ⟨j,rfl⟩
    exact all j
  have count := finrank_span_finset_le_card (R:=K) S
  change Module.finrank K (span K (S:Set A)) ≤ S.card at count
  rw [t,finrank_top] at count
  have sc : S.card ≤ W.card := card_image_le
  have wc : W.card ≤ (range n).card+(gaps.image (n+·)).card := card_union_le ..
  have gc : (gaps.image (n+·)).card ≤ gaps.card := card_image_le
  rw [card_range] at wc
  omega

/-- Any strictly increasing list of nongaps within this range is linearly independent. -/
theorem linearIndependent_nongap_poles (v : ℕ → A) (gaps : Finset ℕ)
    (zero_gap : ∀ j∈gaps, v j=0)
    (monic : ∀ i j, i∉gaps → j∉gaps → v i*v j-v (i+j) ∈ poleSpan K v (i+j))
    (full : span K (Set.range v)=⊤) {m : ℕ} (h : Fin m → ℕ) (inc : StrictMono h)
    (nongap : ∀ j, h j∉gaps) (small : ∀ j, h j+gaps.card<Module.finrank K A) :
    LinearIndependent K (v ∘ h) := by
  induction m with
  | zero => exact linearIndependent_empty_type
  | succ m ih =>
    apply linearIndependent_fin_succ'.mpr
    constructor
    · exact ih (h ∘ Fin.castSucc) (inc.comp (by intro i j hij; exact hij))
        (fun j => nongap j.castSucc) (fun j => small j.castSucc)
    · have below : span K (Set.range (Fin.init (v ∘ h))) ≤ poleSpan K v (h (Fin.last m)) := by
        apply span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact subset_span ⟨h i.castSucc,inc (Fin.castSucc_lt_last i),rfl⟩
      exact fun old => pole_separation v gaps zero_gap monic full (nongap (Fin.last m)) (small (Fin.last m)) (below old)

end
end ConvexHoles
