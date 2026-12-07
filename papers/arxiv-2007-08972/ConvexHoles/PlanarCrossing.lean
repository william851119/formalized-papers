import ConvexHoles.OrderedCrossing
import Mathlib.Topology.Order.IntermediateValue

namespace ConvexHoles
open Set Finset
open scoped Classical Topology
noncomputable section

def xCoord (r : ℝ) : Space 2 →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj 0).toLinearMap+r • (EuclideanSpace.proj 1).toLinearMap

private def yCoord : Space 2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj 1).toLinearMap

private theorem coords_joint (r : ℝ) {a b : Space 2} (x : xCoord r a=xCoord r b)
    (y : yCoord a=yCoord b) : a=b := by
  change a 0+r*a 1=b 0+r*b 1 at x
  change a 1=b 1 at y
  ext i
  fin_cases i
  · change a 0=b 0
    rw [y] at x
    exact add_right_cancel x
  · exact y

theorem shear_exists (W : Finset (Space 2)) : ∃ r : ℝ, Set.InjOn (xCoord r) (W : Set (Space 2)) := by
  let bad := (W.product W).image fun xy => (xy.2 0-xy.1 0)/(xy.1 1-xy.2 1)
  obtain ⟨r,hr⟩ := Finset.exists_notMem bad
  refine ⟨r,fun a ha b hb sx => ?_⟩
  apply coords_joint r sx
  by_contra y
  apply hr
  refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,?_⟩
  change (b 0-a 0)/(a 1-b 1)=r
  change a 1≠b 1 at y
  rw [div_eq_iff (sub_ne_zero.mpr y)]
  change a 0+r*a 1=b 0+r*b 1 at sx
  rw [mul_sub]
  linarith only [sx]

private def lineAt (r : ℝ) (a c : Space 2) (z : ℝ) : Space 2 :=
  AffineMap.lineMap a c ((z-xCoord r a)/(xCoord r c-xCoord r a))

private theorem x_lineAt {r : ℝ} {a c : Space 2} (h : xCoord r a<xCoord r c) (z : ℝ) :
    xCoord r (lineAt r a c z)=z := by
  simp only [lineAt,AffineMap.lineMap_apply_module,map_add,map_smul,smul_eq_mul]
  field_simp [sub_ne_zero.mpr h.ne']
  ring

private theorem lineAt_mem {r z : ℝ} {a c : Space 2} (lo : xCoord r a<z) (hi : z<xCoord r c) :
    lineAt r a c z∈openSegment ℝ a c :=
  lineMap_mem_openSegment ℝ _ _ ⟨div_pos (sub_pos.mpr lo) (sub_pos.mpr (lo.trans hi)),
    (div_lt_one (sub_pos.mpr (lo.trans hi))).mpr (by linarith)⟩

private theorem lineAt_ne {r : ℝ} {a b c : Space 2} (ab : xCoord r a<xCoord r b)
    (bc : xCoord r b<xCoord r c) {V : Finset (Space 2)} (gp : GeneralPosition V)
    (av : a∈V) (bv : b∈V) (cv : c∈V) : yCoord (lineAt r a c (xCoord r b))≠yCoord b := by
  intro h
  have eq := coords_joint r (x_lineAt (ab.trans bc) _) h
  let L := affineSpan ℝ ({a,c} : Set (Space 2))
  have mem : b∈L := eq ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have rk : Module.finrank ℝ L.direction≤1 := by
    dsimp only [L]
    rw [direction_affineSpan]
    exact (collinear_pair ℝ a c).finrank_le_one
  have all : ({a,b,c} : Finset _)⊆V.filter (·∈L) :=
    Finset.insert_subset (mem_filter.mpr ⟨av,left_mem_affineSpan_pair ..⟩)
      (Finset.insert_subset (mem_filter.mpr ⟨bv,mem⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨cv,right_mem_affineSpan_pair ..⟩)))
  have lim := (Finset.card_le_card all).trans (gp L (by omega))
  have eab : a≠b := fun e => ab.ne (congrArg _ e)
  have ebc : b≠c := fun e => bc.ne (congrArg _ e)
  have eac : a≠c := fun e => (ab.trans bc).ne (congrArg _ e)
  simp [eab,ebc,eac] at lim
  omega

private theorem cross_of_turns {r : ℝ} {a b c d : Space 2}
    (ab : xCoord r a<xCoord r b) (bc : xCoord r b<xCoord r c) (cd : xCoord r c<xCoord r d)
    (neq₁ : yCoord (lineAt r a c (xCoord r b))≠yCoord b)
    (neq₂ : yCoord (lineAt r b d (xCoord r c))≠yCoord c)
    (turn : decide (yCoord b<yCoord (lineAt r a c (xCoord r b)))=
      decide (yCoord c<yCoord (lineAt r b d (xCoord r c)))) :
    (openSegment ℝ a c∩openSegment ℝ b d).Nonempty := by
  let f (z : ℝ) := yCoord (lineAt r a c z)-yCoord (lineAt r b d z)
  have ct : Continuous f := by unfold f lineAt yCoord; fun_prop
  have left : lineAt r b d (xCoord r b)=b := by simp [lineAt]
  have right : lineAt r a c (xCoord r c)=c := by simp [lineAt,sub_ne_zero.mpr (ab.trans bc).ne']
  have lr : (0<f (xCoord r b) ∧ f (xCoord r c)<0) ∨ (f (xCoord r b)<0 ∧ 0<f (xCoord r c)) := by
    change (0<_-_ ∧ _-_<0) ∨ (_-_<0 ∧ 0<_-_)
    rw [left,right]
    simp only [decide_eq_decide] at turn
    rcases lt_or_gt_of_ne neq₁ with h|h
    · exact Or.inr ⟨sub_neg.mpr h,sub_pos.mpr (lt_of_le_of_ne (not_lt.mp (fun z => h.not_gt (turn.mpr z))) neq₂)⟩
    · exact Or.inl ⟨sub_pos.mpr h,sub_neg.mpr (turn.mp h)⟩
  have zero : (0:ℝ)∈f '' Ioo (xCoord r b) (xCoord r c) :=
    lr.elim (fun h => intermediate_value_Ioo' bc.le ct.continuousOn ⟨h.2,h.1⟩)
      (fun h => intermediate_value_Ioo bc.le ct.continuousOn ⟨h.1,h.2⟩)
  obtain ⟨z,hz,middle⟩ := zero
  have eq := coords_joint r ((x_lineAt (ab.trans bc) z).trans (x_lineAt (bc.trans cd) z).symm)
    (sub_eq_zero.mp middle)
  exact ⟨_,lineAt_mem (ab.trans hz.1) hz.2,eq ▸ lineAt_mem hz.1 (hz.2.trans cd)⟩

/-- Every seventeen distinct planar points in general position contain
four points with crossing open diagonals. -/
theorem seventeen_crossing (W : Finset (Space 2)) (gp : GeneralPosition W) (large : 16<W.card) :
    ∃ a∈W,∃ b∈W,∃ c∈W,∃ d∈W,a≠c ∧ b≠d ∧ Disjoint ({a,c} : Finset _) {b,d} ∧
      (openSegment ℝ a c∩openSegment ℝ b d).Nonempty := by
  obtain ⟨r,inj⟩ := shear_exists W
  letI := LinearOrder.lift' (fun x : ↥W => xCoord r x.val) (fun x y h => Subtype.ext (inj x.property y.property h))
  let color (a b c : ↥W) := decide (yCoord b.val<yCoord (lineAt r a.val c.val (xCoord r b.val)))
  obtain ⟨a,b,c,d,ab,bc,cd,same⟩ := consecutive_triples (I:=↥W) (by simpa using large) color
  have ac := ab.trans bc
  have bd := bc.trans cd
  refine ⟨a,a.property,b,b.property,c,c.property,d,d.property,
    fun h => ac.ne (Subtype.ext h),fun h => bd.ne (Subtype.ext h),?_,?_⟩
  · simp [ab.ne',bc.ne,(ac.trans cd).ne',cd.ne']
  · exact cross_of_turns ab bc cd (lineAt_ne ab bc gp a.property b.property c.property)
      (lineAt_ne bc cd gp b.property c.property d.property) same

/-- A separating first coordinate on the finite configuration extends to a
linear coordinate pencil with no degeneracy. -/
theorem exists_planar_pencil (W : Finset (Space 2)) :
    ∃ X Y : Space 2 →ₗ[ℝ] ℝ,Set.InjOn X (W : Set _) ∧
      ∀ u v : ℝ,u • X+v • Y=0 → u=0 ∧ v=0 := by
  obtain ⟨r,inj⟩ := shear_exists W
  refine ⟨xCoord r,yCoord,inj,?_⟩
  intro u v eq
  have at₀ := LinearMap.congr_fun eq (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have at₁ := LinearMap.congr_fun eq (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  simp [xCoord,yCoord,EuclideanSpace.proj] at at₀ at₁
  exact ⟨at₀,by simpa [at₀] using at₁⟩

end
end ConvexHoles
