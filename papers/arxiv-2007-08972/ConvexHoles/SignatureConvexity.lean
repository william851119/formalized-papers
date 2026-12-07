import ConvexHoles.SignatureTriangles
import Mathlib.Analysis.Convex.Caratheodory

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- A point strictly inside a counterclockwise triangle. -/
def InTriangleCertificate {ι : Type*} (σ : ι→ι→ι→Bool) (p a b c : ι) :=
  σ a b c=true ∧ σ a b p=true ∧ σ b c p=true ∧ σ c a p=true

/-- A specified nonextreme point has a strictly enclosing triangle. -/
theorem triangle_at_inner_point {A : Finset (Space 2)} {p : Space 2} (gp : GeneralPosition A)
    (large : 4≤A.card) (pa : p∈A) (inside : p∈convexHull ℝ (A.erase p:Set _)) :
    ∃a∈A.erase p,∃b∈A.erase p,∃c∈A.erase p,
      a≠b ∧ a≠c ∧ b≠c ∧ InTriangleCertificate tripleSign p a b c := by
  rw [convexHull_eq_union] at inside
  simp only [Set.mem_iUnion] at inside
  obtain ⟨T,sub,ind,inT⟩ := inside
  have size : T.card≤3 := by
    have h := ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa using h
  have room : 3≤(A.erase p).card := by rw [card_erase_of_mem pa]; omega
  obtain ⟨S,ts,sa,three⟩ := Finset.exists_subsuperset_card_eq (show T⊆A.erase p from sub) size room
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp three
  have ap : a∈A.erase p := sa (by simp)
  have bp : b∈A.erase p := sa (by simp)
  have cp : c∈A.erase p := sa (by simp)
  have mem : p∈convexHull ℝ ({a,b,c}:Set _) := by
    simpa only [coe_insert,coe_singleton] using convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr ts) inT
  have nz := orientation_nonzero gp (mem_erase.mp ap).2 (mem_erase.mp bp).2 (mem_erase.mp cp).2 ab ac bc
  have ccw {x y z : Space 2} (xa : x∈A.erase p) (ya : y∈A.erase p) (za : z∈A.erase p)
      (xy : x≠y) (xz : x≠z) (yz : y≠z) (pos : 0<planarOrientation x y z)
      (mem : p∈convexHull ℝ ({x,y,z}:Set _)) : InTriangleCertificate tripleSign p x y z := by
    obtain ⟨h₁,h₂,h₃⟩ := (mem_triangle_iff_sides pos).mp mem
    have strict {i j : Space 2} (ip : i∈A.erase p) (jp : j∈A.erase p) (ij : i≠j)
        (h : 0≤planarOrientation i j p) : tripleSign i j p=true := by
      apply decide_eq_true
      exact h.lt_of_ne (orientation_nonzero gp (mem_erase.mp ip).2 (mem_erase.mp jp).2 pa
        ij (mem_erase.mp ip).1 (mem_erase.mp jp).1).symm
    exact ⟨decide_eq_true pos,strict xa ya xy h₁,strict ya za yz h₂,strict za xa xz.symm h₃⟩
  rcases lt_or_gt_of_ne nz with h|h
  · have pos : 0<planarOrientation a c b := by rw [orientation_swap]; linarith
    have same : ({a,c,b}:Set _)={a,b,c} := by ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    have newMem : p∈convexHull ℝ ({a,c,b}:Set _) := same ▸ mem
    exact ⟨a,ap,c,cp,b,bp,ac,ab,bc.symm,ccw ap cp bp ac ab bc.symm pos newMem⟩
  · exact ⟨a,ap,b,bp,c,cp,ab,ac,bc,ccw ap bp cp ab ac bc h mem⟩

theorem nonconvex_triangle_iff {A : Finset (Space 2)} (gp : GeneralPosition A) (large : 4≤A.card) :
    ¬ConvexPosition A ↔ ∃ p∈A,∃ a∈A.erase p,∃ b∈A.erase p,∃ c∈A.erase p,
      a≠b ∧ a≠c ∧ b≠c ∧ InTriangleCertificate tripleSign p a b c := by
  constructor
  · intro neg
    unfold ConvexPosition at neg
    push_neg at neg
    obtain ⟨p,pa,nonext⟩ := neg
    have inside : p∈convexHull ℝ (A.erase p:Set _) := by
      by_contra h
      exact nonext ((extreme_iff_not_in_erase pa).mpr h)
    exact ⟨p,pa,triangle_at_inner_point gp large pa inside⟩
  · rintro ⟨p,pa,a,ap,b,bp,c,cp,_,_,_,h⟩
    obtain ⟨h₀,h₁,h₂,h₃⟩ := h
    simp only [tripleSign,decide_eq_true_eq] at *
    exact not_convex_of_triangle pa ap bp cp h₀ h₁.le h₂.le h₃.le

end
end ConvexHoles
