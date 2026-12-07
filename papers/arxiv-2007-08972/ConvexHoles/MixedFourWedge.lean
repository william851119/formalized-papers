import ConvexHoles.TerminalTripleSupport
import ConvexHoles.WedgeTruncation

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- Claim 22.5 for a mixed reflex four-window. The first three points
are retained by truncation. For a sector touching the backward vertex
they control any proposed hole through that vertex. For another sector,
the five left points in the closed half-plane already give the bound. -/
theorem mixed_four_wedge_count
    (sixFive : FiniteWedgeBound 6 5 false false) (fiveFive : FiniteWedgeBound 5 5 true false)
    {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B)) (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,L a<L b) (inj : Set.InjOn L (B : Set _))
    (no : ¬(dividedHoles A B).Nonempty) {c u v a b : Space 2} (K : ReflexCoordinates c u v)
    (ca : c∈A) (ua : u∈A) (cu : c≠u) (ul : L u<L c) (vr : L c<L v)
    (forward : ∀x∈A,x∈reflexWedge c u v → x≠c → x≠u → x≠v → L c<L x)
    (last : ∀x∈A,x∉(convexHull ℝ (A:Set _)).extremePoints ℝ → L x≤L c)
    (size : (A.filter (·∈reflexWedge c u v)).card=6)
    (aa : a∈A) (ba : b∈A) (ac : c≠a) (bc : c≠b) (ab : a≠b)
    (sub : planarWedge c a b ⊆ reflexWedge c u v)
    (adj : ∀x∈A,x∈planarWedge c a b → x=c ∨ x=a ∨ x=b)
    (T : Finset (Space 2)) (tb : T⊆B) (three : T.card=3) (tj : ∀p∈T,p∈planarWedge c a b)
    (first : ∀p∈T,∀q∈B,q∉T → L p<L q) : (B.filter (·∈reflexWedge c u v)).card≤4 := by
  let W := reflexWedge c u v
  let C := A.filter (·∈W)
  let D := B.filter (·∈W)
  let J := planarWedge c a b
  let H := K.α ⁻¹' Set.Iic 0
  have A' : C⊆A := filter_subset ..
  have B' : D⊆B := filter_subset ..
  have side := mixed_reflex_halfplane K ca L.toAffineMap sep ul vr forward
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x xa xb=>(sep x xa x xb).false)
  have cc : c∈C := mem_filter.mpr ⟨ca,(K.wide c).mpr (.inl K.αc.le)⟩
  have uc : u∈C := mem_filter.mpr ⟨ua,(K.wide u).mpr (.inr K.βu.le)⟩
  have am : a∈C := mem_filter.mpr ⟨aa,sub (wedge_vertices ..).2.1⟩
  have bm : b∈C := mem_filter.mpr ⟨ba,sub (wedge_vertices ..).2.2⟩
  have ah : C.erase u=A.filter (·∈H) := by
    ext x
    constructor
    · intro mem
      obtain ⟨xu,xc⟩ := mem_erase.mp mem
      exact mem_filter.mpr ⟨A' xc,side x (mem_union_left _ (A' xc)) (mem_filter.mp xc).2 xu⟩
    · intro mem
      obtain ⟨xa,xh⟩ := mem_filter.mp mem
      have xα : K.α x≤0 := xh
      exact mem_erase.mpr ⟨fun eq=>(not_le_of_gt zero_lt_one : ¬(1:ℝ)≤0) (by simpa [eq,K.αu] using xα),mem_filter.mpr ⟨xa,(K.wide x).mpr (.inl xα)⟩⟩
  have bh : D=B.filter (·∈H) := by
    ext x
    constructor
    · intro xd
      have xb := B' xd
      exact mem_filter.mpr ⟨xb,side x (mem_union_right _ xb) (mem_filter.mp xd).2 (fun eq=>Finset.disjoint_left.mp dis ua (eq ▸ xb))⟩
    · intro mem
      exact mem_filter.mpr ⟨(mem_filter.mp mem).1,(K.wide x).mpr (.inl (mem_filter.mp mem).2)⟩
  by_contra! many
  obtain ⟨cut,card,keep⟩ := initial_right_cut C D L (fun x xc y yd=>sep x (A' xc) y (B' yd))
    (inj.mono B') 5 (by decide) many
  let F := D.filter (fun p=>L p≤cut)
  have fd : F⊆D := filter_subset ..
  have szF : F.card=5 := card
  have td : T⊆D := fun p pt=>mem_filter.mpr ⟨tb pt,sub (tj p pt)⟩
  have tf : T⊆F := keep_first_three L td three fd (by omega)
    (fun p pt q qd=>first p pt q (B' qd)) cut (fun p pd=>by simp [F,pd])
  have threeIn : T⊆F.filter (·∈J) := fun p pt=>mem_filter.mpr ⟨tf pt,tj p pt⟩
  have rule : (F.filter (·∈J)).card≤2 := by
    by_cases uj : u∈J
    · have lift := terminal_clipped_transfer gp K ca ua cu dis side tf (fd.trans B') (by omega) tj uj sub keep
      exact abh_sixteen_of_certificate sixFive C F
        (generalPosition_subset gp (union_subset_union A' (fd.trans B'))) size szF L
        (fun x xc y yf=>sep x (A' xc) y (B' (fd yf))) (fun yes=>no (lift yes))
        c cc a am b bm ac bc ab (fun x xc=>adj x (A' xc)) (by simp)
    · let E := C.erase u
      have ec : E⊆C := erase_subset ..
      have n : E.card=5 := by
        dsimp [E]
        rw [card_erase_of_mem uc]
        change (A.filter (·∈reflexWedge c u v)).card-1=5
        omega
      have ea : c∈E := mem_erase.mpr ⟨cu,cc⟩
      have fwd (x) (xe : x∈E) (xc : x≠c) : L c<L x := by
        by_cases eq : x=v
        · exact eq ▸ vr
        obtain ⟨xu,xc'⟩ := mem_erase.mp xe
        exact forward x (A' xc') (mem_filter.mp xc').2 xc xu eq
      have cvx : ConvexPosition E := by
        intro x xe
        by_cases xc : x=c
        · subst x
          exact vertex_of_strict_max E (-L).toAffineMap ea (fun y ye yc=>neg_lt_neg (fwd y ye yc))
        · have ex : x∈(convexHull ℝ (A:Set _)).extremePoints ℝ := by
            by_contra n
            exact (fwd x xe xc).not_ge (last x (A' (ec xe)) n)
          exact inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono (𝕜:=ℝ) (coe_subset.mpr (ec.trans A')))
            ⟨subset_convexHull ℝ _ xe,ex⟩
      have trim : dividedHoles E F ⊆ dividedHoles E D := by
        apply sub_divided Finset.Subset.rfl fd
        apply holes_of_separation (union_subset_union_right fd) L
        intro x xm y ym missing
        have ye : y∉E := fun e=>missing (mem_union_left _ e)
        have yd := (mem_union.mp ym).resolve_left ye
        have after : cut<L y := lt_of_not_ge (fun le=>missing (mem_union_right _ (mem_filter.mpr ⟨yd,le⟩)))
        exact (mem_union.mp xm).elim (fun xe=>sep x (A' (ec xe)) y (B' yd)) (fun xf=>(mem_filter.mp xf).2.trans_lt after)
      have restr : dividedHoles E D ⊆ dividedHoles A B := by
        change dividedHoles (C.erase u) D ⊆ _
        rw [ah,bh]
        exact divided_holes_convex_restriction A B H (Convex.affine_preimage _ (convex_Iic _))
      have bound := geometric_wedge_from_finite E F (generalPosition_subset gp (union_subset_union (ec.trans A') (fd.trans B')))
        true false (show FiniteWedgeBound E.card F.card true false by rwa [n,szF]) (fun _=>cvx) (card_pos.mp (by omega))
        L (fun x xe y yf=>sep x (A' (ec xe)) y (B' (fd yf))) (fun found=>no (found.mono (trim.trans restr)))
      have ae : a∈E := mem_erase.mpr ⟨fun eq=>uj (eq ▸ (wedge_vertices c a b).2.1),am⟩
      have be : b∈E := mem_erase.mpr ⟨fun eq=>uj (eq ▸ (wedge_vertices c a b).2.2),bm⟩
      exact bound c a b ea ae be ac bc ab (fun x xe=>adj x (A' (ec xe))) (by simp)
  have := Finset.card_le_card threeIn
  omega

end
end ConvexHoles
