import ConvexHoles.HexagonFan
import ConvexHoles.WedgeComparison

namespace ConvexHoles.Hexagon
open Finset Set
open scoped Classical
noncomputable section

theorem twice_ne {n : ℕ} [NeZero n] (size : 3≤n) (i : Fin n) :
    successor (successor i)≠i := by
  intro eq
  have h := congrArg Fin.val eq
  by_cases step : i.val+1<n
  · have s : (successor i).val=i.val+1 := by simp [successor,step]
    by_cases step' : (successor i).val+1<n
    · have go (k : Fin n) (small : k.val+1<n) : (successor k).val=k.val+1 := by simp [successor,small]
      have h' := go (successor i) step'
      omega
    · have go (k : Fin n) (big : ¬k.val+1<n) : successor k=0 := by simp [successor,big]
      have h' := go (successor i) step'
      rw [h'] at h
      change 0=i.val at h
      omega
  · have s : successor i=0 := by simp [successor,step]
    rw [s] at h
    have one : (successor (0:Fin n)).val=1 := by simp [successor,show 1<n by omega]
    omega

private theorem affine_combo (f : Pt →ᵃ[ℝ] ℝ) (a b : ℝ) (sum : a+b=1) (x y : Pt) :
    f (a • x+b • y)=a*f x+b*f y := by
  rw [show a=1-b by linarith,←AffineMap.lineMap_apply_module,f.apply_lineMap,AffineMap.lineMap_apply_module]
  rfl

/-- The supporting lines of two faces of a convex polygon have unique
intersection parameters along every ray beginning in its interior. -/
private theorem radial_zero (f g : Pt →ᵃ[ℝ] ℝ) {d x y z : Pt}
    (fd : 0<f d) (gd : 0<g d) (fy : f y=0) (gz : g z=0)
    (fz : 0≤f z) (gy : 0≤g y) (xy : x∈openSegment ℝ d y) (xz : x∈openSegment ℝ d z) :
    f z=0 := by
  obtain ⟨a,b,ha,hb,h₁,e⟩ := xy
  obtain ⟨a',b',ha',hb',h₂,e'⟩ := xz
  have ef := congrArg f (e.trans e'.symm)
  have eg := congrArg g (e.trans e'.symm)
  rw [affine_combo f _ _ h₁,affine_combo f _ _ h₂,fy,mul_zero,add_zero] at ef
  rw [affine_combo g _ _ h₁,affine_combo g _ _ h₂,gz,mul_zero,add_zero] at eg
  have hi := mul_le_mul_iff_left₀ fd |>.mp (show a'*f d≤a*f d by linarith only [ef,mul_nonneg hb'.le fz])
  have lo := mul_le_mul_iff_left₀ gd |>.mp (show a*g d≤a'*g d by linarith only [eg,mul_nonneg hb.le gy])
  have eq := lo.antisymm hi
  rw [eq] at ef
  exact (mul_eq_zero.mp (by linarith only [ef] : b'*f z=0)).resolve_left hb'.ne'

/-- With actual interior points in general position the fan index is
unique: two distinct boundary edges cannot receive the same ray. -/
theorem fan_triangle_unique {n : ℕ} [NeZero n] (size : 3≤n) {p : Fin n ↪ Pt}
    (turns : PositiveTurns p) {V : Finset Pt} (gp : GeneralPosition V) (pv : ∀i,p i∈V)
    {d x : Pt} (dv : d∈V) (xv : x∈V) (dx : d≠x)
    (db : ∀i,d≠p i) (xb : ∀i,x≠p i) (dH : d∈convexHull ℝ (Set.range p))
    {i j : Fin n} (inI : x∈convexHull ℝ ({d,p i,p (successor i)}:Set Pt))
    (inJ : x∈convexHull ℝ ({d,p j,p (successor j)}:Set Pt)) : i=j := by
  let h (k : Fin n) := orientationHeight (p k) (p (successor k))
  have two : 2≤n := by omega
  have dd (k) : 0<planarOrientation (p k) (p (successor k)) d := lt_of_le_of_ne (edge_side two turns k dH)
    (orientation_nonzero gp (pv k) (pv _) dv (p.injective.ne (successor_ne two k).symm) (db _).symm (db _).symm).symm
  have hit (k) (ink : x∈convexHull ℝ ({d,p k,p (successor k)}:Set Pt)) :
      ∃y∈openSegment ℝ (p k) (p (successor k)), x∈openSegment ℝ d y := by
    have area := (orientation_cyclic d (p k) (p (successor k))).symm ▸ (dd k)
    have signs := (mem_triangle_iff_sides area).mp ink
    have A := orientation_nonzero gp dv (pv k) xv (db k) dx (xb k).symm
    have B := orientation_nonzero gp (pv k) (pv _) xv (p.injective.ne (successor_ne two k).symm) (xb _).symm (xb _).symm
    have C := orientation_nonzero gp (pv (successor k)) dv xv (db (successor k)).symm (xb (successor k)).symm dx
    obtain ⟨y,edge,ray⟩ := triangle_ray_hits_edge
      (show 0<planarOrientation (p (successor k)) d (p k) by rwa [orientation_cyclic])
      (lt_of_le_of_ne signs.2.2 C.symm) (lt_of_le_of_ne signs.1 A.symm) (lt_of_le_of_ne signs.2.1 B.symm)
    exact ⟨y,by rwa [openSegment_symm ℝ (p k) (p (successor k))],ray⟩
  obtain ⟨y,ye,xy⟩ := hit i inI
  obtain ⟨z,ze,xz⟩ := hit j inJ
  have edgezero (k) (z) (inside : z∈openSegment ℝ (p k) (p (successor k))) : h k z=0 := by
    obtain ⟨a,b,_,_,eq,rfl⟩ := inside
    rw [affine_combo _ _ _ eq]
    simp [h]
  have nonneg (k t) : 0≤h k (p t) := by simpa [h] using edge_side two turns k (subset_convexHull ℝ _ (Set.mem_range_self t))
  have pos (k t) (w) (inside : w∈openSegment ℝ (p t) (p (successor t))) : 0≤h k w := by
    obtain ⟨a,b,aa,bb,eq,rfl⟩ := inside
    rw [affine_combo _ _ _ eq]
    exact add_nonneg (mul_nonneg aa.le (nonneg k t)) (mul_nonneg bb.le (nonneg k _))
  have hz := radial_zero (h i) (h j) (by simpa [h] using dd i) (by simpa [h] using dd j) (edgezero i y ye) (edgezero j z ze)
    (pos i j z ze) (pos j i y ye) xy xz
  obtain ⟨a,b,ha,hb,eq,rfl⟩ := ze
  rw [affine_combo _ _ _ eq] at hz
  have endpoint (k) (zero : h i (p k)=0) : k=i ∨ k=successor i := by
    by_contra! bad
    exact (edge_orientation two turns i k bad.1 bad.2).ne' (by simpa [h] using zero)
  obtain rfl|js := endpoint j ((mul_eq_zero.mp ((add_eq_zero_iff_of_nonneg
    (mul_nonneg ha.le (nonneg i j)) (mul_nonneg hb.le (nonneg i _))).mp hz).1).resolve_left ha.ne')
  · rfl
  obtain back|same := endpoint (successor j) ((mul_eq_zero.mp ((add_eq_zero_iff_of_nonneg
    (mul_nonneg ha.le (nonneg i j)) (mul_nonneg hb.le (nonneg i _))).mp hz).2).resolve_left hb.ne')
  · exact False.elim (twice_ne size i (js ▸ back))
  · exact False.elim (successor_ne two j (same.trans js.symm))

end
end ConvexHoles.Hexagon
