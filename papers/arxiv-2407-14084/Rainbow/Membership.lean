import Rainbow

/-! Sample support in §2.2 of arXiv:2407.14084v1. The colors in the
definition of an ordered triangle distinguish the two displayed orders on pp. 2–3. -/

namespace Rainbow

universe u
variable {V : Type u} {g : Graph V} {vr vg vb u₀ vr' vg' vb' u' : V}

/-- Section 2.1 resamples subject to equality of unordered blue edges. Its
resampled red-opposite vertex can be either endpoint of the original edge. -/
theorem resample_anchor (shared : endpoints vr' u' = endpoints vr u₀) :
    vr' = vr ∨ vr' = u₀ := by
  have mem : endpoints vr' u' vr' := Or.inl rfl
  rw [shared] at mem
  exact mem

/-- Recover the support tuple from two ordered triangles and the equality of the
sampled blue edges as *unordered* pairs. No orientation of that equality is fixed. -/
def sampledSource (first : Ordered g vr vg vb) (second : Ordered g vr' vg' vb')
    (blue : g.color vr u₀ = some .blue)
    (shared : endpoints vr' u' = endpoints vr u₀) : Source g vr where
  x1 := vg
  x2 := vb
  y := u₀
  z := vr'
  z1 := vg'
  z2 := vb'
  first := first
  second := second
  blue := blue
  anchor := resample_anchor shared

/-- The tuple used at the beginning of the proof on p. 3 has exactly these coordinates. -/
theorem sampledSource_coordinates (first : Ordered g vr vg vb) (second : Ordered g vr' vg' vb')
    (blue : g.color vr u₀ = some .blue) (shared : endpoints vr' u' = endpoints vr u₀) :
    ∃ s : Source g vr,
      s.x1 = vg ∧ s.x2 = vb ∧ s.y = u₀ ∧ s.z = vr' ∧ s.z1 = vg' ∧ s.z2 = vb' :=
  ⟨sampledSource first second blue shared, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- In the p. 2 sentence immediately after the definition of Tₓ, the first two
vertices are swapped. The edge from vᵣ to vᵦ is green, whereas Sₓ requires blue. -/
theorem printedOrder_impossible (first : Ordered g vr vg vb) :
    ¬ ∃ s : Source g vr, s.x1 = vb ∧ s.x2 = vg := by
  rintro ⟨s, h, _⟩
  have edge := s.first.1
  rw [h, first.2.2] at edge
  contradiction

namespace Example

inductive Vertex where
  | r | g | b
  deriving DecidableEq, Repr

def triangleColor : Vertex → Vertex → Option Color
  | .r, .g | .g, .r => some .blue
  | .g, .b | .b, .g => some .red
  | .r, .b | .b, .r => some .green
  | _, _ => none

def triangle : Graph Vertex where
  color := triangleColor
  symm left right := by cases left <;> cases right <;> rfl
  loopless a := by cases a <;> rfl

end Example

open Example in
/-- Both samples may use the same rainbow triangle and the same blue edge.
This realizes the corrected tuple while refuting membership in the printed order. -/
theorem threeVertex_counterexample :
    (∃ s : Source triangle .r,
      s.x1 = .g ∧ s.x2 = .b ∧ s.y = .g ∧ s.z = .r ∧ s.z1 = .g ∧ s.z2 = .b) ∧
    ¬ (∃ s : Source triangle .r, s.x1 = .b ∧ s.x2 = .g) := by
  have tri : Ordered triangle .r .g .b := ⟨rfl, rfl, rfl⟩
  exact ⟨sampledSource_coordinates (u₀ := .g) (u' := .g) tri tri rfl rfl,
    printedOrder_impossible tri⟩

end Rainbow
