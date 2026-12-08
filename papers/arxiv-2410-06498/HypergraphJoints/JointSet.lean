import HypergraphJoints.Geometry

namespace HypergraphJoints.Pattern
open Finset Function
open scoped Classical
noncomputable section
variable {d r : ℕ} {K : Type*} [Field K] (H : Pattern d r) {L : Fin r → Type*}
    [∀ i, Fintype (L i)] {F : Flats K d L}

theorem nonisolated {w : H.Edge → ℝ} (hw : H.Covers w) (j : Fin d) :
    ∃ e : H.Edge, j ∈ H.vertices e := by
  by_contra! missing
  have bound := hw.cover j
  simp [load,missing] at bound
  linarith

omit [∀ i, Fintype (L i)] in
theorem Forms.unique_point {w : H.Edge → ℝ} (hw : H.Covers w) {p q : Space K d} {T : H.Tuple L}
    (first : H.Forms L F p T) (second : H.Forms L F q T) : p = q := by
  obtain ⟨A,origin,charts⟩ := first
  have allzero : A.symm q = 0 := by
    funext j
    obtain ⟨e,he⟩ := H.nonisolated hw j
    have belongs := second.contains H L e
    rw [charts] at belongs
    obtain ⟨x,hx,eq⟩ := belongs
    have eq' : A x = q := eq
    rw [←eq',A.symm_apply_apply]
    exact hx j he
  exact origin.symm.trans ((congrArg A allzero.symm).trans (A.apply_symm_apply q))

/-- Enumerate all joints without multiplicity, using the uniquely determined point
of each realizing tuple. This also proves that the set is finite over infinite fields. -/
def jointPoints (F : Flats K d L) : Finset (Space K d) :=
  univ.biUnion fun T : H.Tuple L => if h : ∃ p, H.Forms L F p T then {h.choose} else ∅

theorem jointPoints_iff {w : H.Edge → ℝ} (hw : H.Covers w) (p : Space K d) :
    p ∈ H.jointPoints F ↔ H.IsJoint L F p := by
  constructor
  · intro mem
    obtain ⟨T,_,ht⟩ := mem_biUnion.mp mem
    by_cases h : ∃ p, H.Forms L F p T
    · rw [dif_pos h,mem_singleton] at ht
      exact ⟨T,ht ▸ h.choose_spec⟩
    · simp [h] at ht
  · rintro ⟨T,valid⟩
    apply mem_biUnion.mpr
    refine ⟨T,mem_univ _,?_⟩
    have h : ∃ p, H.Forms L F p T := ⟨p,valid⟩
    rw [dif_pos h,mem_singleton]
    exact valid.unique_point H hw h.choose_spec

def allJoints (F : Flats K d L) (nonempty : ∀ i l, (F i l : Set (Space K d)).Nonempty)
    (dim : ∀ i l, Module.finrank K (F i l).direction = H.dim i)
    {w : H.Edge → ℝ} (hw : H.Covers w) : Configuration K H (H.jointPoints F) L where
  point := Subtype.val
  point_injective := Subtype.val_injective
  flat := F
  flat_nonempty := nonempty
  flat_dimension := dim
  joint p := (H.jointPoints_iff hw p.val).mp p.property

end
end HypergraphJoints.Pattern
