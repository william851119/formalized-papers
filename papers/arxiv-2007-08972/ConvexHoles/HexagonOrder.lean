import ConvexHoles.HexagonSector
import ConvexHoles.PlanarCrossing
import ConvexHoles.SignatureRealization

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- A shear chosen to give distinct first coordinates leaves all oriented
areas unchanged. Slopes from its leftmost point therefore order the rays. -/
private theorem shear_slope {r : ℝ} {u a b : Pt}
    (ha : xCoord r u < xCoord r a) (hb : xCoord r u < xCoord r b) :
    0<planarOrientation u a b ↔
      (a 1-u 1)/(xCoord r a-xCoord r u)<(b 1-u 1)/(xCoord r b-xCoord r u) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr hb)]
  change 0 < (a 0-u 0)*(b 1-u 1)-(a 1-u 1)*(b 0-u 0) ↔
    (a 1-u 1)*(b 0+r*b 1-(u 0+r*u 1))<(b 1-u 1)*(a 0+r*a 1-(u 0+r*u 1))
  constructor <;> intro h <;> linarith only [h]

/-- Every finite nonempty set in convex position and general position admits
a cyclic labeling with positive ordered triples, in the original coordinates. -/
theorem cyclic_enumeration {V B : Finset Pt} (gp : GeneralPosition V) (bv : B⊆V)
    (conv : ConvexPosition B) (non : B.Nonempty) :
    ∃ p : Fin B.card ↪ Pt,univ.image p=B ∧ PositiveTurns p := by
  obtain ⟨r,inj⟩ := shear_exists B
  obtain ⟨u,ub,least⟩ := exists_min_image B (xCoord r) non
  have pos {x} (xb : x∈B) (ne : x≠u) : xCoord r u<xCoord r x :=
    lt_of_le_of_ne (least x xb) (fun e => ne (inj xb ub e.symm))
  let slope (x : Pt) := (x 1-u 1)/(xCoord r x-xCoord r u)
  have before {x y} (xb : x∈B) (yb : y∈B) (xu : x≠u) (yu : y≠u) :
      0<planarOrientation u x y ↔ slope x<slope y := shear_slope (pos xb xu) (pos yb yu)
  let D := insert 0 (B.image slope)
  let lo := D.min' ⟨0,mem_insert_self ..⟩ - 1
  have lowest {x} (xb : x∈B) : lo<slope x := by
    have e := min'_le D (slope x) (mem_insert_of_mem (mem_image_of_mem slope xb))
    dsimp [lo]
    linarith
  let key (x : Pt) := if x=u then lo else slope x
  have unique : Set.InjOn key (B:Set Pt) := by
    intro x hx y hy eq
    by_cases xu : x=u
    · subst x
      by_contra bad
      exact (lowest hy).ne (by simpa [key,bad,eq_comm] using eq)
    by_cases yu : y=u
    · subst y
      exact False.elim ((lowest hx).ne (by simpa [key,xu] using eq.symm))
    by_contra xy
    have n := orientation_nonzero gp (bv ub) (bv hx) (bv hy) (Ne.symm xu) (Ne.symm yu) xy
    have se : slope x=slope y := by simpa [key,xu,yu] using eq
    rcases lt_or_gt_of_ne n with negative|positive
    · have p : 0<planarOrientation u y x := by rw [orientation_swap]; linarith
      exact (before hy hx yu xu |>.mp p).ne se.symm
    · exact (before hx hy xu yu |>.mp positive).ne se
  obtain ⟨e,order⟩ := sorted_labeling B key unique rfl
  let p := e.toEmbedding.trans (Function.Embedding.subtype (·∈B))
  have el (i) : p i∈B := (e i).property
  have image : univ.image p=B := by
    ext x
    constructor
    · intro hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact el i
    · intro hx
      exact mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  refine ⟨p,image,?_⟩
  have minKey {x} (xb : x∈B) : key u≤key x := by
    by_cases eq : x=u
    · rw [eq]
    · simpa [key,eq] using (lowest xb).le
  have base {i j : Fin B.card} (ij : i<j) (ni : p i≠u) (nj : p j≠u) :
      0<planarOrientation u (p i) (p j) := by
    apply (before (el i) (el j) ni nj).mpr
    have h : key (p i)<key (p j) := order ij
    simpa [key,ni,nj] using h
  intro i j k ij jk
  have after {s t : Fin B.card} (st : s<t) : p t≠u := by
    intro eq
    have le := minKey (el s)
    have lt : key (p s)<key (p t) := order st
    rw [eq] at lt
    exact le.not_gt lt
  have ju := after ij
  have ku := after jk
  by_cases iu : p i=u
  · rw [iu]; exact base jk ju ku
  by_contra! neg
  have ik := base (ij.trans jk) iu ku
  have ij' := base ij iu ju
  have jk' := base jk ju ku
  apply not_convex_of_triangle (el j) (mem_erase.mpr ⟨ju.symm,ub⟩)
    (mem_erase.mpr ⟨p.injective.ne ij.ne,el i⟩) (mem_erase.mpr ⟨p.injective.ne jk.ne.symm,el k⟩)
    ik ij'.le _ _ conv
  · rw [orientation_swap]
    exact neg_nonneg.mpr neg
  · exact (orientation_cyclic u (p j) (p k)).trans (orientation_cyclic (p j) (p k) u) ▸ jk'.le

end
end ConvexHoles.Hexagon
