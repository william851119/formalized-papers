import HypergraphJoints.Geometry
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace HypergraphJoints
open Finset Function
open scoped Classical
noncomputable section
variable {d r : ℕ} {K : Type*} [Field K]

/-- Restricting to the complementary coordinates identifies the direction of each
axis-parallel flat with a coordinate vector space of the stated dimension. -/
def coordinateEquiv (s : Finset (Fin d)) : coordinateSpace K s ≃ₗ[K] (↥(sᶜ) → K) where
  toFun x j := x.val j.val
  invFun y := ⟨fun j => if h : j ∈ s then 0 else y ⟨j,mem_compl.mpr h⟩, by
    intro j hj; simp [hj]⟩
  left_inv x := by
    ext j
    by_cases h : j ∈ s
    · simp [h, x.property j h]
    · simp [h]
  right_inv y := by ext j; simp [mem_compl.mp j.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinate_finrank (s : Finset (Fin d)) :
    Module.finrank K (coordinateSpace K s) = d - s.card := by
  rw [(coordinateEquiv (K := K) s).finrank_eq, Module.finrank_pi, Fintype.card_coe, card_compl,
    Fintype.card_fin]

namespace Axis

def extension (s : Finset (Fin d)) (v : s → K) : Fin d → K :=
  fun j => if h : j ∈ s then v ⟨j,h⟩ else 0

def flat (s : Finset (Fin d)) (v : s → K) : AffineSubspace K (Space K d) :=
  AffineSubspace.mk' (extension s v) (coordinateSpace K s)

theorem mem_flat {s : Finset (Fin d)} {v : s → K} {x : Space K d} :
    x ∈ flat s v ↔ ∀ j : s, x j = v j := by
  change (∀ j ∈ s, x j - extension s v j = 0) ↔ _
  constructor
  · intro h j; simpa [extension,j.property] using sub_eq_zero.mp (h j j.property)
  · intro h j hj; simp [extension,hj,h ⟨j,hj⟩]

theorem finite_dim (s : Finset (Fin d)) (v : s → K) :
    Module.finrank K (flat s v).direction = d - s.card := by
  rw [flat, AffineSubspace.direction_mk', coordinate_finrank]

theorem translated (s : Finset (Fin d)) (x : Space K d) :
    flat s (fun i : s => x i) =
      (coordinateFlat K s).map (AffineEquiv.constVAdd K (Space K d) x).toAffineMap := by
  ext y
  rw [mem_flat]
  constructor
  · intro hy
    refine ⟨y-x, ?_, ?_⟩
    · intro j hj
      change y j - x j = 0
      exact sub_eq_zero.mpr (hy ⟨j,hj⟩)
    · change x + (y-x) = y
      abel
  · rintro ⟨z,hz,rfl⟩ j
    change x j + z j = x j
    rw [show z j = 0 from hz j j.property, add_zero]

/-- A distinct color for each coordinate subset in Section 6. -/
structure Axes (d r : ℕ) where
  coords : Fin r → Finset (Fin d)
  pos : ∀ i, (coords i).Nonempty
  proper : ∀ i, (coords i).card < d

namespace Axes
variable (S : Axes d r)

def pattern : Pattern d r where
  dim i := d - (S.coords i).card
  dim_pos i := Nat.sub_pos_of_lt (S.proper i)
  dim_lt i := Nat.sub_lt (by have := S.proper i; omega) (card_pos.mpr (S.pos i))
  edges i := {S.coords i}
  nonempty i := singleton_nonempty _
  uniform i e h := by simp only [mem_singleton] at h; subst e; have := S.proper i; omega

theorem edge_eq (e : S.pattern.Edge) : S.pattern.vertices e = S.coords e.1 :=
  mem_singleton.mp e.2.property

instance singleClass (i : Fin r) : Unique (S.pattern.Class i) where
  default := ⟨S.coords i,mem_singleton_self _⟩
  uniq e := Subtype.ext (mem_singleton.mp e.property)

def weights (w : Fin r → ℝ) : S.pattern.Edge → ℝ := fun e => w e.1

theorem subtotal (w : Fin r → ℝ) (i : Fin r) : S.pattern.subtotal (S.weights w) i = w i := by
  rw [Pattern.subtotal, Fintype.sum_subsingleton _ (default : S.pattern.Class i)]
  rfl

theorem covers {w : Fin r → ℝ} (nn : ∀ i, 0 ≤ w i)
    (cover : ∀ j, 1 ≤ ∑ i, if j ∈ S.coords i then w i else 0) :
    S.pattern.Covers (S.weights w) := by
  refine ⟨fun e => nn e.1, fun j => ?_⟩
  unfold Pattern.load
  rw [Fintype.sum_sigma]
  simpa only [S.edge_eq,weights,Fintype.sum_unique] using cover j

end Axes
end Axis
end
end HypergraphJoints
