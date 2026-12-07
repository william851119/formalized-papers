import RedBlue.WindowCounts

namespace RedBlue.AngularWindow
open Finset
open scoped Classical
noncomputable section

variable {R B : Finset Point} {c : Point} (W : AngularWindow (R∪B) c)

theorem block_triangles_disjoint {e f : ℝ×ℝ}
    (ge : Sweep.Good (W.angles R) (W.angles B) e)
    (gf : Sweep.Good (W.angles R) (W.angles B) f)
    (apart : e.2<f.1 ∨ f.2<e.1) :
    Disjoint (triangles R B (W.sector e.1 e.2)) (triangles R B (W.sector f.1 f.2)) := by
  apply Finset.disjoint_left.mpr
  intro A he hf
  obtain ⟨⟨sub,card⟩,one,_⟩ := mem_triangles.mp he
  have two := (mem_triangles.mp hf).2.1
  obtain ⟨x,xa⟩ : (A.erase c).Nonempty := by
    apply card_pos.mp
    by_cases h : c∈A
    · have := card_erase_add_one h
      omega
    · rw [erase_eq_of_notMem h,card]
      decide
  obtain ⟨xc,mem⟩ := mem_erase.mp xa
  have ae := ((W.trace _ (W.angles_sub ge.left_mem) _ (W.angles_sub ge.right_mem) ge.lt x (sub mem)).mp
    (one mem)).resolve_left xc
  have af := ((W.trace _ (W.angles_sub gf.left_mem) _ (W.angles_sub gf.right_mem) gf.lt x (sub mem)).mp
    (two mem)).resolve_left xc
  rcases apart with lt|lt <;> linarith [ae.2.1,ae.2.2,af.2.1,af.2.2]

end
end RedBlue.AngularWindow
