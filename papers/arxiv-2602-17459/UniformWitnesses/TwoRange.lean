import UniformWitnesses.NonStar
import UniformWitnesses.Boundary

namespace UniformWitnesses
open Finset Construction
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For the interval construction, the high and low one-center classes
are both necessary for a family outside all full stars. -/
theorem section3_1_range (z w : V) (zw : z≠w) (Z : Finset V) {d s : ℕ}
    (sub : Z⊆univ\({z,w}:Finset V)) (space : d≤(univ\({z,w}:Finset V)).card)
    (sp : 0<s) (hs : s≤d) :
    (∀ v, twoFamily z w Z d s≠star v d) ↔
      s≤Z.card ∧ d-s+1≤((univ\({z,w}:Finset V))\Z).card := by
  let K : Finset V := {z,w}
  let U := univ\K
  let F := twoFamily z w Z d s
  have full (v : V) (all : ∀ X∈F, v∈X) : F=star v d := by
    apply eq_of_subset_of_card_le
    · intro X hX
      exact mem_filter.mpr ⟨SmallVC.Polynomial.mem_layer.mpr (mem_family.mp hX).1,all X hX⟩
    · rw [SmallVC.Polynomial.fullStar_card]
      exact (family_card (twoOwner z w Z s) z (by simp) (two_owner_mem z w Z s) d).ge
  constructor
  · intro nonstar
    constructor
    · by_contra! low
      apply nonstar w (full w ?_)
      intro X hX
      have weak : ¬s≤((X\K)∩Z).card := by
        have := card_le_card (inter_subset_right (s₁:=X\K) (s₂:=Z))
        omega
      have hx : twoOwner z w Z s (X\K)∈X := (mem_family.mp hX).2
      simpa [twoOwner,weak] using hx
    · by_contra! short
      apply nonstar z (full z ?_)
      intro X hX
      by_contra xz
      have own : twoOwner z w Z s (X\K)∈X := (mem_family.mp hX).2
      by_cases high : s≤((X\K)∩Z).card
      · exact xz (by simpa [twoOwner,high] using own)
      have xw : w∈X := by simpa [twoOwner,high] using own
      have single : X∩K={w} := by ext i; simp [K]; grind
      have xc : X.card=d+1 := (mem_family.mp hX).1
      have eq := card_sdiff_add_card_inter X K
      rw [single,card_singleton] at eq
      have drop := card_sdiff_add_card_inter (X\K) Z
      have included : (X\K)\Z⊆U\Z := sdiff_subset_sdiff_left _ (sdiff_subset_sdiff_left _ (subset_univ _))
      have lim := card_le_card included
      change (U\Z).card<d-s+1 at short
      omega
  · rintro ⟨hi,lo⟩ v eq
    obtain ⟨X,hX,abs⟩ := two_avoids_point z w zw Z sub hi lo space sp hs v
    exact abs (mem_filter.mp (eq ▸ hX : X∈star v d)).2

/-- At all positive ground sizes below the corrected threshold, the stated
uniformity and cardinality already force a full star. -/
theorem section3_1_small_ground {n d : ℕ} (np : 0<n) (small : n≤d+2)
    (F : Finset (Finset (Fin n))) (uniform : Uniform F (d+1)) (size : F.card=(n-1).choose d) :
    ∃ z, F=star z d := by
  by_cases edge : n=d+2
  · subst n
    apply equality_at_d_add_two uniform
    simpa using size
  let z : Fin n := ⟨0,np⟩
  refine ⟨z,eq_of_subset_of_card_le ?_ ?_⟩
  · intro X hX
    have xc := uniform X hX
    have sub := subset_univ X
    have top : (univ : Finset (Fin n)).card≤X.card := by simp [xc]; omega
    have eq := eq_of_subset_of_card_le sub top
    exact mem_filter.mpr ⟨SmallVC.Polynomial.mem_layer.mpr xc,eq ▸ mem_univ _⟩
  · rw [SmallVC.Polynomial.fullStar_card,Fintype.card_fin,size]

end
end UniformWitnesses
