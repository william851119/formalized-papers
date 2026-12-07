import ConvexHoles.PoleInterpolation

namespace ConvexHoles
open Submodule
open scoped Classical
noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Multiplication with monic leading pole orders closes the full span of
the one-place basis under multiplication. -/
def poleAlgebra (v : ℕ → A) (G : Finset ℕ) (one : v 0=1) (zero : ∀ j∈G,v j=0)
    (monic : ∀ a b, a∉G → b∉G → v a*v b-v (a+b) ∈ poleSpan K v (a+b)) : Subalgebra K A := by
  let W := span K (Set.range v)
  have elem (i : ℕ) : v i∈W := subset_span (Set.mem_range_self i)
  have mul (i j : ℕ) : v i*v j∈W := by
    by_cases gi : i∈G
    · simp [zero i gi]
    by_cases gj : j∈G
    · simp [zero j gj]
    have grow : poleSpan K v (i+j)≤W := span_mono (Set.image_subset_range _ _)
    exact (W.sub_mem_iff_left (elem _)).mp (grow (monic i j gi gj))
  have one' : (1:A)∈W := one ▸ elem 0
  exact {
    carrier := W
    mul_mem' := by
      intro a b ha hb
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i,rfl⟩ := ha
        induction hb using Submodule.span_induction with
        | mem b hb => obtain ⟨j,rfl⟩ := hb; exact mul i j
        | zero => simp
        | add b c _ _ h1 h2 => simpa [mul_add] using W.add_mem h1 h2
        | smul c b _ h => simpa [mul_smul_comm] using W.smul_mem c h
      | zero => simp
      | add a a' _ _ h1 h2 => simpa [add_mul] using W.add_mem h1 h2
      | smul c a _ h => simpa [smul_mul_assoc] using W.smul_mem c h
    one_mem' := one'
    add_mem' := W.add_mem
    zero_mem' := W.zero_mem
    algebraMap_mem' := fun c => by simpa [Algebra.smul_def] using W.smul_mem c one' }

end
end ConvexHoles
