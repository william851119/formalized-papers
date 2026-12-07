import ConvexHoles.CoordinateLift
import ConvexHoles.HeightOrder
import Mathlib.Analysis.Convex.Segment

namespace ConvexHoles
open Set Finset
open scoped Classical Topology
noncomputable section
variable {d m : ℕ}

def realFirst (r : ℝ) : Space 1 := r • axis 0

@[simp] theorem realFirst_apply (r : ℝ) (i : Fin 1) : realFirst r i=r := by
  have hi : i=Fin.last 0 := Subsingleton.elim ..
  simp [realFirst,axis,hi,EuclideanSpace.single_apply]

private theorem first_sandwich {I : Type*} (s : I → ℝ) {S : Finset I} {x y z : I}
    (hx : x∈S) (hz : z∈S) (lo : s x<s y) (hi : s y<s z) :
    realFirst (s y)∈convInterior ((fun u => realFirst (s u)) '' (S : Set I)) := by
  let D := convexHull ℝ ((fun u => realFirst (s u)) '' (S : Set I))
  have sub : (fun v : Space 1 => v 0) ⁻¹' Ioo (s x) (s z) ⊆ D := by
    intro v hv
    have mem : v 0∈segment ℝ (s x) (s z) := by
      rw [segment_eq_Icc (lo.trans hi).le]
      exact ⟨hv.1.le,hv.2.le⟩
    obtain ⟨a,b,ha,hb,eq,sum⟩ := mem
    have eqv : a • realFirst (s x)+b • realFirst (s z)=v := by
      ext j
      have same : j=0 := Subsingleton.elim ..
      rw [same]
      simpa only [PiLp.add_apply,PiLp.smul_apply,realFirst_apply] using sum
    rw [←eqv]
    have mx : realFirst (s x)∈D := subset_convexHull ℝ _ ⟨x,hx,rfl⟩
    have mz : realFirst (s z)∈D := subset_convexHull ℝ _ ⟨z,hz,rfl⟩
    exact (convex_convexHull ℝ _) mx mz ha hb eq
  apply interior_mono sub
  have op : IsOpen ((fun v : Space 1 => v 0) ⁻¹' Ioo (s x) (s z)) :=
    isOpen_Ioo.preimage (PiLp.continuous_apply _ _ _)
  rw [op.interior_eq]
  exact ⟨by simpa using lo,by simpa using hi⟩

def stageIndex (d k : ℕ) : Fin (d+1) := ⟨min k d,Nat.lt_succ_of_le (min_le_right ..)⟩

@[simp] theorem stageIndex_succ (i : Fin d) : stageIndex d (i.val+1)=i.succ := by
  apply Fin.ext
  exact min_eq_left i.isLt

def firstWeight : ℕ → ℝ := coordinateWeight ({0} : Finset (Space 0)) 0

theorem firstHeight_strictMono (m : ℕ) : StrictMono (fun b : BinaryWord m => bitHeight firstWeight m b.val) :=
  bitHeight_strictMono firstWeight (coordinateWeight_super _ _) m

/-- Stage k retains the first k+1 coordinates. Its stored bound dominates
all weights used so far and initializes the next coordinate's schedule. -/
def chartStage (d m : ℕ) : (k : ℕ) → (BinaryPoint (d+1) m → Space (k+1)) × ℝ
  | 0 => (fun x => realFirst (bitHeight firstWeight m (x 0).val),
      (heightStage ({0} : Finset (Space 0)) 0 m).2)
  | k+1 =>
    let a := chartStage d m k
    (addCoordinate a.1 (stageIndex d (k+1)) a.2,
      (heightStage (univ.image a.1) a.2 m).2)

def chartInside (d m k : ℕ) (y : BinaryPoint (d+1) m) (U : Finset (BinaryPoint (d+1) m)) : Prop :=
  (chartStage d m k).1 y∈convInterior ((chartStage d m k).1 '' (U : Set (BinaryPoint (d+1) m)))

theorem weighted_horton_lift (d m : ℕ) : HortonLift (chartInside d m) := by
  constructor
  · intro S y x z hx hz lo hi
    exact first_sandwich (fun x : BinaryPoint (d+1) m => bitHeight firstWeight m (x 0).val)
      hx hz (firstHeight_strictMono m lo) (firstHeight_strictMono m hi)
  · intro i S U cut y target inside
    change addCoordinate _ (stageIndex d (i.val+1)) _ y∈convInterior (addCoordinate _ _ _ '' _)
    rw [stageIndex_succ]
    exact coordinate_lift _ _ _ cut target inside

def hortonPoint (d m : ℕ) : BinaryPoint (d+1) m → Space (d+1) := (chartStage d m d).1

theorem horton_top (d m : ℕ) (y : BinaryPoint (d+1) m) (U : Finset (BinaryPoint (d+1) m)) :
    chartInside d m d y U ↔ hortonPoint d m y∈convInterior (hortonPoint d m '' (U : Set _)) := Iff.rfl

private theorem stage_injective_prefix {d m k : ℕ} {x y : BinaryPoint (d+1) m}
    (eq : (chartStage d m k).1 x=(chartStage d m k).1 y) (j : Fin (d+1)) (hj : j.val≤k)
    (hk : k≤d) : x j=y j := by
  induction k with
  | zero =>
    have jz : j=0 := Fin.ext (by change j.val=0; omega)
    subst j
    have val := congrArg (fun v : Space 1 => v 0) eq
    change realFirst (bitHeight firstWeight m (x 0).val) 0=realFirst (bitHeight firstWeight m (y 0).val) 0 at val
    simp only [realFirst_apply] at val
    exact (firstHeight_strictMono m).injective val
  | succ k ih =>
    let s := chartStage d m k
    change addCoordinate s.1 (stageIndex d (k+1)) s.2 x=addCoordinate s.1 _ s.2 y at eq
    by_cases h : j.val≤k
    · apply ih _ h (by omega)
      simpa only [dropHeight_addCoordinate] using congrArg (dropHeight (k+1)) eq
    · have which : stageIndex d (k+1)=j := Fin.ext (by change min (k+1) d=j.val; rw [min_eq_left hk]; omega)
      rw [which] at eq
      have last := congrArg (fun v : Space ((k+1)+1) => v (Fin.last (k+1))) eq
      simp only [addCoordinate,appendHeight_last] at last
      exact (bitHeight_strictMono _ (coordinateWeight_super _ _) m).injective last

theorem hortonPoint_injective (d m : ℕ) : Function.Injective (hortonPoint d m) := by
  intro x y h
  funext i
  exact stage_injective_prefix h i (Nat.le_of_lt_succ i.isLt) le_rfl

end
end ConvexHoles
