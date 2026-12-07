import ConvexHoles.GeometricLemmas
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Fin.Tuple.Basic

namespace ConvexHoles
open Set Function
open scoped Topology
noncomputable section
variable {d : ℕ}

def appendHeight (p : Space d) (z : ℝ) : Space (d+1) :=
  WithLp.toLp 2 (Fin.snoc (fun i => p i) z)

@[simp] theorem appendHeight_castSucc (p : Space d) (z : ℝ) (i : Fin d) :
    appendHeight p z i.castSucc=p i := by simp [appendHeight]
@[simp] theorem appendHeight_last (p : Space d) (z : ℝ) :
    appendHeight p z (Fin.last d)=z := by simp [appendHeight]

def axis (d : ℕ) : Space (d+1) := EuclideanSpace.single (Fin.last d) 1

theorem appendHeight_add_axis (p : Space d) (z a : ℝ) :
    appendHeight p (z+a)=appendHeight p z+a • axis d := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [axis,EuclideanSpace.single_apply]
  · simp [axis,EuclideanSpace.single_apply,Fin.castSucc_ne_last]

def dropHeight (d : ℕ) : Space (d+1) →L[ℝ] Space d := LinearMap.toContinuousLinearMap {
  toFun := fun x => WithLp.toLp 2 (fun i : Fin d => x i.castSucc)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

@[simp] theorem dropHeight_append (p : Space d) (z : ℝ) : dropHeight d (appendHeight p z)=p := by
  ext i
  exact appendHeight_castSucc _ _ i

theorem dropHeight_surjective (d : ℕ) : Surjective (dropHeight d) := fun p => ⟨appendHeight p 0,by simp⟩

private theorem reconstruct (x : Space (d+1)) : appendHeight (dropHeight d x) (x (Fin.last d))=x := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · exact appendHeight_castSucc ..

private theorem drop_eq_iff {x y : Space (d+1)} :
    dropHeight d x=dropHeight d y ↔ ∃ c : ℝ,x=y+c • axis d := by
  constructor
  · intro same
    use x (Fin.last d)-y (Fin.last d)
    conv_lhs => rw [←reconstruct x,same]
    conv_rhs => lhs; rw [←reconstruct y]
    rw [←appendHeight_add_axis]
    congr 1
    ring
  · rintro ⟨c,rfl⟩
    have zero : dropHeight d (axis d)=0 := by
      ext i
      change axis d i.castSucc=0
      simp [axis,EuclideanSpace.single_apply,Fin.castSucc_ne_last]
    simp [zero]

private theorem projectedInterior_congr {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (f : E →L[ℝ] F) (g : E →L[ℝ] G) (fs : Surjective f) (gs : Surjective g)
    (eq : ∀ x y,f x=f y ↔ g x=g y) (S : Set E) (u : E) :
    f u∈convInterior (f '' S) ↔ g u∈convInterior (g '' S) := by
  have same : f ⁻¹' (f '' (convexHull ℝ S))=g ⁻¹' (g '' (convexHull ℝ S)) := by
    ext x
    constructor <;> rintro ⟨a,ha,h⟩
    · exact ⟨a,ha,(eq _ _).mp h⟩
    · exact ⟨a,ha,(eq _ _).mpr h⟩
  have hullf : convexHull ℝ (f '' S)=f '' (convexHull ℝ S) := f.toLinearMap.image_convexHull S |>.symm
  have hullg : convexHull ℝ (g '' S)=g '' (convexHull ℝ S) := g.toLinearMap.image_convexHull S |>.symm
  change u∈f ⁻¹' interior (convexHull ℝ (f '' S)) ↔ u∈g ⁻¹' interior (convexHull ℝ (g '' S))
  rw [hullf,hullg,(f.isOpenMap fs).preimage_interior_eq_interior_preimage f.continuous _,
    (g.isOpenMap gs).preimage_interior_eq_interior_preimage g.continuous _,same]

private theorem project_surjective (e : Space (d+1)) : Surjective (project e) := fun z =>
  ⟨z.val,Submodule.orthogonalProjection_mem_subspace_eq_self z⟩

def signedAxis (d : ℕ) (positive : Bool) : Space (d+1) := if positive then axis d else -axis d

@[simp] theorem signedAxis_true (d : ℕ) : signedAxis d true=axis d := rfl
@[simp] theorem signedAxis_false (d : ℕ) : signedAxis d false= -axis d := rfl

theorem dropHeight_project (s : Bool) (S : Set (Space (d+1))) (u : Space (d+1)) :
    dropHeight d u∈convInterior (dropHeight d '' S) ↔
    project (signedAxis d s) u∈convInterior (project (signedAxis d s) '' S) := by
  apply projectedInterior_congr _ _ (dropHeight_surjective _) (project_surjective _)
  intro x y
  rw [drop_eq_iff,same_project_iff]
  cases s
  · constructor <;> rintro ⟨c,h⟩ <;> exact ⟨-c,by simpa using h⟩
  · rfl

end
end ConvexHoles
