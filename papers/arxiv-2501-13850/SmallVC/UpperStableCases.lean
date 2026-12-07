import SmallVC.UpperTerminals
import SmallVC.UpperStableSplit
import SmallVC.SingletonForcing

namespace SmallVC
open Finset Function
open scoped Classical
noncomputable section

/-- Combine the periodic and terminating cases of the map from Lemma 5.3.
Only the quantitative bounds for terminating orbits remain as inputs. -/
theorem singleton_stability_cases (d : ℕ) (hd : 2≤d)
    (counts : ∀ {n : ℕ} {F : Finset (Finset (Fin n))} {G : Finset (Fin n)}
      {b : Fin n → Fin n}, Uniform F (d+1) → UniformWitness F 1 →
      (∀ a∈G, b a∉G) → (∀ X∈F, ∀ a∈X, a∈G → b a∈X) →
      (∀ z, ∃ X∈F, z∉X) →
      (F.filter (fun X => Disjoint X G)).card ≤ 6*(n-G.card)*n^(d-2) →
      F.card+(n-1-G.card).choose d ≤ (n-1).choose d + 6*(n-G.card)*n^(d-2) ∧
      F.card+(G.card-1).choose (d-1) ≤ (n-1).choose d + 6*(n-G.card)*n^(d-2)) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n →
      ∀ F : Finset (Finset (Fin n)), Uniform F (d+1) → UniformWitness F 1 →
      ((∃ z, ∀ X∈F, z∈X) ∧ F.card ≤ (n-1).choose d) ∨
        (F.card:ℝ) ≤ (n-1).choose d - c*(n:ℝ)^(d-1) := by
  classical
  obtain ⟨c₁,p₁,N₁,periodic⟩ := claim5_5 d hd
  obtain ⟨c₂,p₂,N₂,arithmetic⟩ := stability_arithmetic d hd
  refine ⟨min c₁ c₂,lt_min p₁ p₂,max (2*d) (max N₁ N₂),?_⟩
  intro n hn F uniform sing
  by_cases center : ∃ z, ∀ X∈F, z∈X
  · obtain ⟨z,all_⟩ := center
    exact Or.inl ⟨⟨z,all_⟩,common_vertex_bound uniform all_⟩
  right
  obtain ⟨G,f,fixed,fwd,missed⟩ := claim5_4 hd (by omega) uniform sing
  have closed (a) (ag : a∈G) (X) (xf : X∈F) (ax : a∈X) := fwd X xf a ax ag
  have coe0 : 0≤(n:ℝ)^(d-1) := by positivity
  by_cases loop : ∃ a, ∃ k : ℕ, 0<k ∧ f^[k] a=a ∧ ∀ i<k, f^[i] a∈G
  · have every (X) (xf : X∈F) : ∃ W, Missing F X W := by
      obtain ⟨W,m,_⟩ := sing X xf
      exact ⟨W,m⟩
    have bound := periodic (by omega) F uniform every G f fixed closed loop
    exact bound.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left ..) coe0) _)
  · obtain ⟨b,bad,cl⟩ := terminal_map F G f closed loop
    have nonstar : ∀ z, ∃ X∈F, z∉X := by simpa only [not_exists,not_forall,Classical.not_imp,exists_prop] using center
    obtain ⟨far,near⟩ := counts uniform sing bad cl nonstar missed
    have gn : G.card≤n := by simpa using card_le_univ G
    have bound := arithmetic n (by omega) G.card F.card gn far near
    exact bound.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_right ..) coe0) _)

end
end SmallVC
