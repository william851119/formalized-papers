import SmallVC.UpperLongCycle

namespace SmallVC
open Finset Function
noncomputable section

/-- Claim 5.5. A member meeting a good cycle contains the whole cycle.
For a two-cycle use Theorem 1.4. For a longer cycle apply Frankl–Pach
after deleting three of its vertices. -/
theorem claim5_5 (d : ℕ) (hd : 2≤d) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ {n : ℕ}, N≤n →
      ∀ F : Finset (Finset (Fin n)), Uniform F (d+1) → (∀ X∈F, ∃ W, Missing F X W) →
      ∀ (G : Finset (Fin n)) (f : Fin n → Fin n), (∀ a∈G, f a≠a) →
      (∀ a∈G, ∀ X∈F, a∈X → f a∈X) →
      (∃ a, ∃ k : ℕ, 0<k ∧ f^[k] a=a ∧ ∀ i<k, f^[i] a∈G) →
      (F.card:ℝ) ≤ (n-1).choose d - c*(n:ℝ)^(d-1) := by
  obtain ⟨c₂,p₂,N₂,two⟩ := two_vertices_stability d hd
  obtain ⟨c₃,p₃,N₃,three⟩ := three_vertices_stability d hd
  refine ⟨min c₂ c₃,lt_min p₂ p₃,max N₂ N₃,?_⟩
  intro n hn F uni missing G f fixed closed cycle
  obtain ⟨a,k,pos,period,good⟩ := cycle
  have ag : a∈G := good 0 pos
  have ne := fixed a ag
  have atLeastTwo : 2≤k := by
    by_contra! h
    have : k=1 := by omega
    exact ne (by simpa [this] using period)
  have sg : f a∈G := good 1 (by omega)
  have back (X) (xf : X∈F) (i : ℕ) (hi : i≤k) (inX : f^[i] a∈X) : a∈X := by
    have walk (j : ℕ) (l : i+j≤k) : f^[i+j] a∈X := by
      induction j with
      | zero => simpa using inX
      | succ j ih =>
        rw [show i+(j+1)=(i+j)+1 by omega,Function.iterate_succ_apply']
        exact closed _ (good _ (by omega)) X xf (ih (by omega))
    have h := walk (k-i) (by omega)
    rwa [show i+(k-i)=k by omega,period] at h
  by_cases short : f (f a)=a
  · apply le_trans _ (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left c₂ c₃) (by positivity)) _)
    apply two (le_trans (le_max_left ..) hn) F uni missing {a,f a} (card_pair ne.symm)
    intro X xf
    by_cases ax : a∈X
    · exact Or.inr (insert_subset ax (singleton_subset_iff.mpr (closed a ag X xf ax)))
    · exact Or.inl (disjoint_left.mpr (by
        intro x hx mem
        rcases mem_insert.mp mem with rfl|one
        · exact ax hx
        · obtain rfl := mem_singleton.mp one
          exact ax (back X xf 1 (by omega) hx)))
  · have next := fixed (f a) sg
    apply le_trans _ (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_right c₂ c₃) (by positivity)) _)
    apply three (le_trans (le_max_right ..) hn) F uni missing {a,f a,f (f a)}
    · simp [ne.symm,Ne.symm short,next.symm]
    · intro X xf
      by_cases ax : a∈X
      · have sx := closed a ag X xf ax
        exact Or.inr (insert_subset ax (insert_subset sx (singleton_subset_iff.mpr (closed _ sg X xf sx))))
      · exact Or.inl (disjoint_left.mpr (by
          intro x hx mem
          rcases mem_insert.mp mem with rfl|twoMore
          · exact ax hx
          · rcases mem_insert.mp twoMore with rfl|one
            · exact ax (back X xf 1 (by omega) hx)
            · obtain rfl := mem_singleton.mp one
              exact ax (back X xf 2 (by omega) hx)))

end
end SmallVC
