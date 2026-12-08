import TightJoints.Varieties.IncidenceBound
import TightJoints.SetTheory.CoordinateFlat
import TightJoints.PackingConstruction

namespace TightJoints.Varieties.Importance
open SetTheory Curves Finset Module
open scoped Classical
noncomputable section
variable {r : ℕ} (k m : Fin r→ℕ) (kp : ∀i,0<k i)

abbrev Site (m : Fin r→ℕ) (N : ℕ) := Option (Slot m × Fin N)
abbrev Index (k m : Fin r→ℕ) := Extremizer.Position k m
def coord : Index k m ≃ Fin (dimension k m) := Fintype.equivFinOfCardEq (Extremizer.position_card k m)
def axes : Basis (Index k m) ℚ (Point (dimension k m) ℚ) :=
  (Pi.basisFun ℚ (Fin (dimension k m))).reindex (coord k m).symm

def direction (a : Slot m) : Submodule ℚ (Point (dimension k m) ℚ) :=
  Submodule.span ℚ (Set.range fun j => axes k m ⟨a,j⟩)

theorem direction_rank (a : Slot m) : finrank ℚ (direction k m a)=k a.1 := by
  have lin : LinearIndependent ℚ (fun j : Fin (k a.1) => axes k m ⟨a,j⟩) :=
    (axes k m).linearIndependent.comp (Sigma.mk a) (fun _ _ e=>by simpa using e)
  exact (finrank_span_eq_card lin).trans (Fintype.card_fin _)

theorem own_axis (a : Slot m) (j : Fin (k a.1)) : axes k m ⟨a,j⟩∈direction k m a :=
  Submodule.subset_span ⟨j,rfl⟩

def point {N : ℕ} : Site m N→Point (dimension k m) ℚ
  | none => 0
  | some (a,i) => ((i.val:ℚ)+1) • axes k m ⟨a,⟨0,kp _⟩⟩

private theorem axis_value (u v : Index k m) :
    axes k m u (coord k m v)=if v=u then 1 else 0 := by
  simp [axes,Basis.reindex_apply,Pi.basisFun_apply,Pi.single_apply]

theorem point_inj {N : ℕ} : Function.Injective (point k m kp (N:=N)) := by
  rintro (_|⟨a,i⟩) (_|⟨b,j⟩) eq
  · rfl
  · have h := congrFun eq (coord k m ⟨b,⟨0,kp _⟩⟩)
    simp [point,axis_value] at h
    have := Nat.cast_nonneg (α:=ℚ) j.val
    linarith
  · have h := congrFun eq (coord k m ⟨a,⟨0,kp _⟩⟩)
    simp [point,axis_value] at h
    have := Nat.cast_nonneg (α:=ℚ) i.val
    linarith
  · have h := congrFun eq (coord k m ⟨a,⟨0,kp _⟩⟩)
    by_cases ab : a=b
    · subst b
      simp [point,axis_value] at h
      exact congrArg (fun z=>some (a,z)) (Fin.ext (by exact_mod_cast h))
    · have diff : (⟨a,⟨0,kp _⟩⟩ : Index k m)≠⟨b,⟨0,kp _⟩⟩ := fun e=>ab (congrArg Sigma.fst e)
      simp [point,axis_value,diff] at h
      have := Nat.cast_nonneg (α:=ℚ) i.val
      linarith

theorem outside_zero (a b : Slot m) (ab : b≠a) (t : Fin (k b.1))
    {v : Point (dimension k m) ℚ} (hv : v∈direction k m a) : v (coord k m ⟨b,t⟩)=0 := by
  let ev := LinearMap.proj (R:=ℚ) (φ:=fun _ : Fin (dimension k m) => ℚ) (coord k m ⟨b,t⟩)
  have sub : direction k m a≤LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change axes k m ⟨a,j⟩ (coord k m ⟨b,t⟩)=0
    rw [axis_value,if_neg (fun e=>ab (congrArg Sigma.fst e))]
  exact sub hv

def flat {N : ℕ} (p : Site m N) (a : Slot m) :=
  AffineSubspace.mk' (point k m kp p) (direction k m a)

theorem flat_eq_central {N : ℕ} (a b : Slot m) (i : Fin N) :
    flat k m kp (some (b,i)) a=flat k m kp (N:=N) none a ↔ b=a := by
  constructor
  · intro h
    by_contra ne
    have inside := AffineSubspace.self_mem_mk' (point k m kp (some (b,i))) (direction k m a)
    change point k m kp (some (b,i))∈flat k m kp _ a at inside
    rw [h] at inside
    have v : point k m kp (some (b,i))∈direction k m a := by
      simpa [flat,point,AffineSubspace.mem_mk'] using inside
    have bd := outside_zero k m a b ne ⟨0,kp _⟩ v
    simp [point,axis_value] at bd
    have := Nat.cast_nonneg (α:=ℚ) i.val
    linarith
  · rintro rfl
    apply AffineSubspace.ext_of_direction_eq
    · simp [flat]
    · refine ⟨point k m kp (some (b,i)),AffineSubspace.self_mem_mk' ..,?_⟩
      simpa [flat,point,AffineSubspace.mem_mk'] using
        (direction k m b).smul_mem ((i.val:ℚ)+1) (own_axis k m b ⟨0,kp _⟩)

def choices (N : ℕ) (a : Slot m) := univ.image (fun p : Site m N => flat k m kp p a)
abbrev Label (N : ℕ) := (a : Slot m) × ↥(choices k m kp N a)
def pick {N : ℕ} (p : Site m N) (a : Slot m) : Label k m kp N := ⟨a,⟨_,mem_image_of_mem _ (mem_univ p)⟩⟩
def marks {N : ℕ} (p : Site m N) := univ.image (pick k m kp p)
def color {N : ℕ} (l : Label k m kp N) := l.1.1

theorem label_direction {N : ℕ} (l : Label k m kp N) : l.2.val.direction=direction k m l.1 := by
  obtain ⟨p,_,eq⟩ := mem_image.mp l.2.property
  rw [←eq,flat,AffineSubspace.direction_mk']

def variety {N : ℕ} (l : Label k m kp N) : Variety ℚ (dimension k m) :=
  Coordinate.flatVariety (k:=k l.1.1) l.2.val (by
    obtain ⟨p,_,eq⟩ := mem_image.mp l.2.property
    rw [←eq]
    exact AffineSubspace.mk'_nonempty ..)
    (by rw [label_direction]; exact direction_rank k m l.1)

@[simp] theorem variety_degree {N : ℕ} (l : Label k m kp N) : (variety k m kp l).degree=1 := rfl
@[simp] theorem variety_dim {N : ℕ} (l : Label k m kp N) : (variety k m kp l).dim=k l.1.1 := rfl

end
end TightJoints.Varieties.Importance
