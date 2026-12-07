import ConvexHoles.HexagonEndOrder
import ConvexHoles.HexagonCap

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- The actual second-sector vertex determines the side of vq containing
the two exclusive outer vertices of the first sector. The two supporting
lines have different exterior triples by outer-polygon minimality. -/
theorem positive_end_side {V A : Finset Pt} (gp : GeneralPosition V) (P : Fin 9 ↪ ↥V)
    (outer : ConvexPosition A) (enclosed : ∀i,(P i).val∈convexHull ℝ (A:Set Pt))
    (outerX : (P 6).val∈A) (outerY : (P 7).val∈A) (outerT : (P 8).val∈A)
    (layers : RealSigns P 1 2 3=true ∧ RealSigns P 0 1 2=true ∧
      RealSigns P 1 2 5=true ∧ RealSigns P 2 3 4=true)
    (inner : RealSigns P 1 2 4=true ∧ RealSigns P 2 0 4=true ∧
      RealSigns P 0 2 5=true ∧ RealSigns P 2 3 5=true)
    (first : SectorSigns (RealSigns P) 2 4 1 6 ∧ SectorSigns (RealSigns P) 2 4 1 7)
    (outside : ¬SectorSigns (RealSigns P) 3 5 2 6)
    (second : SectorSigns (RealSigns P) 3 5 2 8) (apart : ¬SectorSigns (RealSigns P) 2 4 1 8)
    (three : (A.filter (fun z => planarOrientation (P 1).val (P 2).val z<0)).card=3)
    (different : ∃z∈A,planarOrientation (P 1).val (P 2).val z<0 ∧
      0≤planarOrientation (P 2).val (P 3).val z) : RealSigns P 2 5 6=true := by
  let pt (i : Fin 9) := (P i).val
  have distinct {i j : Fin 9} (ne : i≠j) : pt i≠pt j := fun e => ne (P.injective (Subtype.ext e))
  have nz (i j k : Fin 9) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      planarOrientation (pt i) (pt j) (pt k)≠0 :=
    orientation_nonzero gp (P i).property (P j).property (P k).property (distinct ij) (distinct ik) (distinct jk)
  have extSign : extendSigns (RealSigns P)=RealSigns P := by funext i j k; exact extendSigns_sound V gp P i j k
  have extreme (i a b c : Fin 9) (ia : pt i∈A) (ab : i≠a) (bb : i≠b) (cb : i≠c) :
      ¬InTriangleCertificate (RealSigns P) i a b c := by
    rintro ⟨o,t₁,t₂,t₃⟩
    simp only [RealSigns,tripleSign,decide_eq_true_eq] at o t₁ t₂ t₃
    have hull : convexHull ℝ ({pt a,pt b,pt c}:Set Pt)⊆convexHull ℝ (A:Set Pt) := by
      apply convexHull_min _ (convex_convexHull ℝ _)
      rintro z (e|e|e)
      · exact e ▸ enclosed a
      · exact e ▸ enclosed b
      · exact (Set.mem_singleton_iff.mp e) ▸ enclosed c
    have mem : pt i∈convexHull ℝ ({pt a,pt b,pt c}:Set Pt) :=
      (mem_triangle_iff_sides o).mpr ⟨t₁.le,t₂.le,t₃.le⟩
    have bad := extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset hull ⟨mem,outer _ ia⟩)
    simpa [distinct ab,distinct bb,distinct cb] using bad
  have facts : EndOrientations (extendSigns (RealSigns P)) := by
    rw [extSign]
    exact ⟨layers,inner,first,outside,second,extreme 8 6 5 2 outerT (by decide) (by decide) (by decide)⟩
  rcases lt_or_gt_of_ne (nz 1 2 8 (by decide) (by decide) (by decide)) with tneg|tpos
  · have flip (i) : planarOrientation (pt 2) (pt 1) (pt i)= -planarOrientation (pt 1) (pt 2) (pt i) := by
      rw [orientation_cyclic,orientation_swap (pt 1) (pt 2) (pt i)]
    have inE {i} (sec : SectorSigns (RealSigns P) 2 4 1 i) : planarOrientation (pt 1) (pt 2) (pt i)<0 := by
      have h : 0<planarOrientation (pt 2) (pt 1) (pt i) := of_decide_eq_true sec.2.1
      rwa [flip,neg_pos] at h
    let E := A.filter (fun z => planarOrientation (pt 1) (pt 2) z<0)
    let T : Finset Pt := {pt 6,pt 7,pt 8}
    have sub : T⊆E := insert_subset (mem_filter.mpr ⟨outerX,inE first.1⟩)
      (insert_subset (mem_filter.mpr ⟨outerY,inE first.2⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨outerT,tneg⟩)))
    have size : T.card=3 := by
      simp [T,distinct (show (6:Fin 9)≠7 by decide),distinct (show (6:Fin 9)≠8 by decide),distinct (show (7:Fin 9)≠8 by decide)]
    have allE : T=E := eq_of_subset_of_card_le sub (show E.card≤T.card by rw [size]; exact three.le)
    obtain ⟨z,za,zneg,zpos⟩ := different
    have zt : z∈T := allE.symm ▸ (show z∈E from mem_filter.mpr ⟨za,zneg⟩)
    have choice : RealSigns P 2 3 6=true ∨ RealSigns P 2 3 7=true ∨ RealSigns P 2 3 8=true := by
      have side (i) (two : (2:Fin 9)≠i) (three_ : (3:Fin 9)≠i) (eq : z=pt i) : RealSigns P 2 3 i=true := by
        apply decide_eq_true
        exact (eq ▸ zpos).lt_of_ne (nz 2 3 i (by decide) two three_).symm
      simp only [T,mem_insert,mem_singleton] at zt
      rcases zt with e|e|e
      · exact Or.inl (side _ (by decide) (by decide) e)
      · exact Or.inr (Or.inl (side _ (by decide) (by decide) e))
      · exact Or.inr (Or.inr (side _ (by decide) (by decide) e))
    apply end_order_shared_support gp P facts
    · rw [extSign]; apply decide_eq_true; change 0<planarOrientation (pt 2) (pt 1) (pt 8); rwa [flip,neg_pos]
    · rwa [extSign]
    · rwa [extSign]
    · rw [extSign]; exact extreme 7 8 2 1 outerY (by decide) (by decide) (by decide)
  · apply end_order_separate_support gp P facts
    rw [extSign]
    exact decide_eq_true tpos

end
end ConvexHoles.Hexagon
