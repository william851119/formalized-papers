import ConvexHoles.Perturbation
import ConvexHoles.PerspectiveHull
import Mathlib.Analysis.Convex.Caratheodory

namespace ConvexHoles
open Set Finset
open scoped Classical
noncomputable section

/-- In general position, a generator in the hull of the other points is an ambient interior point. -/
theorem interior_of_redundant_vertex {d : ℕ} {V A : Finset (Space d)} (gp : GeneralPosition V)
    (sub : A⊆V) {x : Space d} (hx : x∈A) (redundant : x∈convexHull ℝ (A.erase x : Set _)) :
    x∈convInterior (A:Set _) := by
  obtain ⟨ι,fi,z,w,subz,ind,pos,ws,combine⟩ := eq_pos_convex_span_of_mem_convexHull redundant
  letI := fi
  haveI : Nonempty ι := by
    by_contra h
    haveI : IsEmpty ι := not_nonempty_iff.mp h
    simp at ws
  let T := Finset.univ.image z
  let W := affineSpan ℝ (range z)
  have xcomb : univ.affineCombination ℝ z w=x := by
    rwa [Finset.affineCombination_eq_linear_combination _ _ _ ws]
  have xin : x∈W := by rw [←xcomb]; exact affineCombination_mem_affineSpan ws z
  have rk : Module.finrank ℝ W.direction+1=Fintype.card ι := by
    rw [show W.direction=vectorSpan ℝ (range z) from direction_affineSpan ℝ (range z)]
    exact ind.finrank_vectorSpan_add_one
  have size : T.card=Fintype.card ι := by simp [T,Finset.card_image_of_injective _ ind.injective]
  have outside : x∉T := by
    intro hit
    obtain ⟨i,_,he⟩ := mem_image.mp hit
    exact (mem_erase.mp (subz (mem_range_self i))).1 he
  have many : insert x T ⊆ V.filter (·∈W) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | mem
    · exact mem_filter.mpr ⟨sub hx,xin⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      exact mem_filter.mpr ⟨sub ((mem_erase.mp (subz (mem_range_self i))).2),
        subset_affineSpan ℝ _ (mem_range_self _)⟩
  have total : W=⊤ := by
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x,xin⟩).mp
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    by_contra! strict
    have small : Module.finrank ℝ W.direction < d := by simpa using strict
    have bd := (Finset.card_le_card many).trans (gp W small)
    rw [card_insert_of_notMem outside,size,rk] at bd
    omega
  let basis : AffineBasis ι ℝ (Space d) := ⟨z,ind,total⟩
  have inr : x∈interior (convexHull ℝ (Set.range basis)) := by
    rw [basis.interior_convexHull]
    intro i
    change 0 < basis.coord i x
    rw [←xcomb]
    exact (basis.coord_apply_combination_of_mem (mem_univ i) ws).symm ▸ pos i
  exact interior_mono (convexHull_mono (fun y hy => (mem_erase.mp (subz hy)).2)) inr

/-- Definition 10 agrees with the usual absence of l-holes for finite configurations in general position. -/
theorem holeFree_iff_no_hole {d l : ℕ} {V : Finset (Space d)} (gp : GeneralPosition V) :
    HoleFree V l ↔ ∀ A : Finset (Space d), A.card=l → ¬IsHole V A := by
  refine ⟨fun h _ size => h.no_hole size,?_⟩
  intro none A sub size
  by_contra! empty
  apply none A size
  refine ⟨sub,?_,Set.disjoint_left.mpr (fun x hx => empty x hx)⟩
  intro x hx
  apply (extreme_iff_not_in_erase hx).mpr
  exact fun red => empty x (sub hx) (interior_of_redundant_vertex gp sub hx red)

end
end ConvexHoles
