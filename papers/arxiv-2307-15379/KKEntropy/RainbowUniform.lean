import KKEntropy.RainbowSample
import Mathlib.Data.Fintype.Sigma

namespace KKEntropy.Rainbow
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev RootedTriangle (C : Coloring V) := (x : V) × ↥(redEdgesAt C x)

/-- A triangle and its distinguished root/opposite red edge determine one another. -/
def triangleEquiv (C : Coloring V) : RootedTriangle C ≃ ↥(triangles C) := by
  let f (s : RootedTriangle C) : ↥(triangles C) :=
    ⟨insert s.1 s.2.val,mem_biUnion.mpr ⟨s.1,mem_univ _,mem_image.mpr ⟨_,s.2.property,rfl⟩⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,e,he⟩ ⟨b,g,hg⟩ eq
    have E : insert a e = insert b g := congrArg Subtype.val eq
    obtain rfl := unique_root he hg E
    have erase := congrArg (fun t : Finset V => t.erase a) E
    have eq' : e=g := by simpa only [erase_insert (red_avoids he),erase_insert (red_avoids hg)] using erase
    subst g
    rfl
  · rintro ⟨t,ht⟩
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact ⟨⟨a,e,he⟩,rfl⟩

def triangleRoot (C : Coloring V) (s : ↥(triangles C)) := ((triangleEquiv C).symm s).1

/-- The marginal distribution of the root of a uniformly chosen unordered rainbow triangle. -/
theorem uniform_triangle_root (C : Coloring V) (nonempty : 0<(triangles C).card) :
    push (uniform (univ : Finset ↥(triangles C)) (by
      obtain ⟨s,hs⟩ := card_pos.mp nonempty
      exact ⟨⟨s,hs⟩,mem_univ _⟩)) (triangleRoot C)=rootLaw C nonempty := by
  apply Law.ext_mass
  intro v
  rw [push_mass]
  simp only [uniform_mass,mem_univ,if_true,card_univ,Fintype.card_coe]
  rw [←Equiv.sum_comp (triangleEquiv C)]
  simp only [triangleRoot,Equiv.symm_apply_apply,Fintype.sum_sigma]
  have collapse (x : V) : (∑ _ : ↥(redEdgesAt C x),
        if x=v then ((triangles C).card:ℝ)⁻¹ else 0)=
      if x=v then (rooted C v:ℝ)*((triangles C).card:ℝ)⁻¹ else 0 := by
    by_cases h : x=v
    · subst x; simp [rooted]
    · simp [h]
  simp only [collapse,sum_ite_eq',mem_univ,if_true]
  rfl

end
end KKEntropy.Rainbow
