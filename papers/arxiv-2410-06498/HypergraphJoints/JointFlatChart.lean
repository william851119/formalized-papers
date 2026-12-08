import HypergraphJoints.CoordinateSplit
import HypergraphJoints.RankCoordinates
import HypergraphJoints.LexLayers

namespace HypergraphJoints.Pattern
open Finset PolynomialMethod TightJoints.SetTheory.Coordinate
open scoped Classical
noncomputable section
variable {r d : ℕ} {K : Type*} [Field K] (H : Pattern d r) (e : H.Edge)

def alongLinear : (Fin (H.dim e.1)→K) →ₗ[K] Space K d where
  toFun y j := if h : j∈H.mask (.inl e) then y ((H.alongOrder e).symm ⟨j,h⟩) else 0
  map_add' _ _ := by ext j; split <;> simp_all
  map_smul' _ _ := by ext j; split <;> simp_all

def projectLinear : Space K d →ₗ[K] (Fin (H.dim e.1)→K) := LinearMap.pi fun j=>LinearMap.proj (H.alongOrder e j).val

theorem along_at_across (x : Fin (H.dim e.1)→K) (i : Fin (H.vertices e).card) :
    H.alongLinear e x (H.acrossOrder e i).val=0 := by
  have no : (H.acrossOrder e i).val∉H.mask (.inl e) := by simp [mask,(H.acrossOrder e i).prop]
  simp [alongLinear,no]

theorem along_at_along (x : Fin (H.dim e.1)→K) (j : Fin (H.dim e.1)) :
    H.alongLinear e x (H.alongOrder e j).val=x j := by simp [alongLinear,(H.alongOrder e j).prop]

theorem project_along (x : Fin (H.dim e.1)→K) : H.projectLinear e (H.alongLinear e x)=x :=
  funext (H.along_at_along e x)

theorem along_image : Set.range (H.alongLinear (K:=K) e)=coordinateFlat K (H.vertices e) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩ j hj
    obtain ⟨i,hi⟩ := (H.acrossOrder e).surjective ⟨j,hj⟩
    exact (congrArg (fun z : H.vertices e=>H.alongLinear e y z.val) hi).symm.trans (H.along_at_across e y i)
  · intro hx
    refine ⟨H.projectLinear e x,?_⟩
    funext j
    obtain ⟨z,rfl⟩ := (H.sumCoordinate e).surjective j
    cases z with
    | inl i => exact (H.along_at_across e _ i).trans (hx _ (H.acrossOrder e i).prop).symm
    | inr j => exact H.along_at_along e _ j

theorem along_coordinates (x : Fin (H.dim e.1)→K) :
    KKEntropy.Questions.FlatCounts.Jets.coordinates (m:=(H.vertices e).card) 0 x ∘ (H.place e).symm=H.alongLinear e x := by
  funext j
  obtain ⟨z,rfl⟩ := (H.sumCoordinate e).surjective j
  cases z with
  | inl i => exact (H.coords_at_across e 0 x i).trans (H.along_at_across e x i).symm
  | inr i => exact (H.coords_at_along e 0 x i).trans (H.along_at_along e x i).symm

def chartOnFlat (A : Space K d ≃ᵃ[K] Space K d) : Parameters K (H.dim e.1) d where
  param := A.toAffineMap.comp (H.alongLinear e).toAffineMap
  retract := (H.projectLinear e).toAffineMap.comp A.symm.toAffineMap
  left := fun y=>by
    change H.projectLinear e (A.symm (A (H.alongLinear e y)))=y
    rw [A.symm_apply_apply,project_along]

theorem chart_range (A : Space K d ≃ᵃ[K] Space K d) :
    Set.range (H.chartOnFlat e A).param=((coordinateFlat K (H.vertices e)).map A.toAffineMap : Set _) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨H.alongLinear e y,?_,rfl⟩
    change H.alongLinear e y∈(coordinateFlat K (H.vertices e) : Set _)
    rw [←H.along_image (K:=K) e]
    exact Set.mem_range_self y
  · rintro ⟨y,hy,rfl⟩
    have mem : y∈Set.range (H.alongLinear (K:=K) e) := by rw [along_image]; exact hy
    obtain ⟨z,rfl⟩ := mem
    exact ⟨z,rfl⟩

namespace Configuration
variable {H} {P : Type*} [Fintype P] {L : Fin r→Type*} (C : Configuration K H P L)
    {p : P} {T : H.Tuple L} (A : Space K d ≃ᵃ[K] Space K d)
    (origin : A 0=C.point p) (flat : ∀e,C.flat e.1 (T e)=(coordinateFlat K (H.vertices e)).map A.toAffineMap)

def localCoordinates (e : H.Edge) (q : C.sites e.1 (T e)) :=
  (H.chartOnFlat e A).retract (C.point q)

include flat in
theorem chart_local (e : H.Edge) (q : C.sites e.1 (T e)) :
    A (H.alongLinear e (C.localCoordinates A e q))=C.point q := by
  have mem := (mem_filter.mp q.prop).2
  rw [flat] at mem
  have range : C.point q.val∈Set.range (H.chartOnFlat e A).param := by rw [H.chart_range]; exact mem
  obtain ⟨v,hv⟩ := range
  change (H.chartOnFlat e A).param ((H.chartOnFlat e A).retract (C.point q))=C.point q
  rw [←hv,(H.chartOnFlat e A).left]

include origin in
theorem local_center (e : H.Edge) (here : C.sites e.1 (T e)) (hp : here.val=p) :
    C.localCoordinates A e here=0 := by
  change H.projectLinear e (A.symm (C.point here.val))=0
  rw [hp,←origin,A.symm_apply_apply,map_zero]

include flat in
theorem local_rank (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (e : H.Edge) (here : C.sites e.1 (T e)) :
    (lexKept (C.localCoordinates A e) (fun q=>tag q.val) (fun q=>a q.val) here n).card=
      C.rankCount tag a n here.val e.1 (T e) := by
  rw [lexKept_card,rankCount_at]
  let M := H.chartOnFlat e A
  let N := C.flatParameters e.1 (T e)
  have range : Set.range M.param=Set.range N.param := by
    rw [show Set.range M.param=_ from H.chart_range e A,←flat e,show Set.range N.param=_ from param_range ..]
  obtain ⟨B,transition⟩ := chart_transition M N range
  apply assigned_invariant B
  intro q
  apply (transition (C.point q.val) ?_).symm
  rw [range,show Set.range N.param=_ from param_range ..]
  exact (mem_filter.mp q.prop).2

end Configuration
end
end HypergraphJoints.Pattern
