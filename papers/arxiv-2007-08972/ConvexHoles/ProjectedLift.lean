import ConvexHoles.ConeApproximation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

namespace ConvexHoles
open Set Filter
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem convex_above (e : E) {s : Set E} (hs : Convex ℝ s) : Convex ℝ (above e s) := by
  rintro _ ⟨x,hx,a,ha,rfl⟩ _ ⟨y,hy,b,hb,rfl⟩ α β hα hβ norm
  refine ⟨α • x+β • y,hs hx hy hα hβ norm,α*a+β*b,by positivity,?_⟩
  module

private theorem above_base (e : E) (s : Set E) : s⊆above e s :=
  fun x hx => ⟨x,hx,0,le_rfl,by simp⟩

private theorem above_more {x e : E} {s : Set E} (hx : x∈above e s) {a : ℝ} (ha : 0≤a) :
    x+a • e∈above e s := by
  obtain ⟨y,hy,b,hb,rfl⟩ := hx
  exact ⟨y,hy,b+a,add_nonneg hb ha,by rw [add_smul,add_assoc]⟩

theorem hull_below_lift (U V : Set E) (e : E) {t : ℝ} (ht : 0≤t) :
    convexHull ℝ (U∪V)⊆above (-e) (convexHull ℝ (U∪translate V (t • e))) := by
  apply convexHull_min _ (convex_above _ (convex_convexHull ..))
  intro x hx
  rcases hx with hu|hv
  · exact above_base _ _ (subset_convexHull _ _ (Or.inl hu))
  · refine ⟨x+t • e,subset_convexHull _ _ (Or.inr ⟨x,hv,rfl⟩),t,ht,?_⟩
    simp

theorem same_project_iff {x y e : E} :
    project e x=project e y ↔ ∃ c : ℝ,x=y+c • e := by
  change _ ↔ _
  constructor
  · intro h
    have zero : project e (x-y)=0 := by rw [map_sub,h,sub_self]
    have span := Submodule.orthogonalProjection_eq_zero_iff.mp zero
    rw [Submodule.orthogonal_orthogonal] at span
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp span
    exact ⟨c,by rw [hc]; abel⟩
  · rintro ⟨c,rfl⟩
    have zero : project e e=0 := Submodule.orthogonalProjection_eq_zero_iff.mpr
      (by rw [Submodule.orthogonal_orthogonal]; exact Submodule.mem_span_singleton_self _)
    simp [zero]

/-- An interior point has a convex representation with strictly positive
weight on any prescribed point, after extending the segment slightly. -/
theorem positive_weight {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Set H} {u : H} (v : H) (hu : u∈interior C) :
    ∃ y∈C, ∃ a : ℝ, 0<a ∧ a<1 ∧ u=(1-a) • y+a • v := by
  have cont : Continuous (fun c : ℝ => u+c • (u-v)) := by fun_prop
  have limit : Tendsto (fun c : ℝ => u+c • (u-v)) (𝓝[>] 0) (𝓝 u) := by
    simpa using cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0) (a:=0))
  have event := limit.eventually (mem_interior_iff_mem_nhds.mp hu)
  have pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0<s := self_mem_nhdsWithin
  obtain ⟨s,sp,mem⟩ := (pos.and event).exists
  change 0<s at sp
  let a := s/(1+s)
  have den : 0<1+s := by linarith
  have a₀ : 0<a := div_pos sp den
  have a₁ : a<1 := (div_lt_one den).mpr (by linarith)
  refine ⟨u+s • (u-v),mem,a,a₀,a₁,?_⟩
  have eq : (1-a)*s=a := by dsimp [a]; field_simp; ring
  rw [smul_add,smul_smul,eq,smul_sub,sub_smul,one_smul]
  abel

/-- The pointwise part of Lemma 7(b), with a uniform height ultimately
obtained from finitely many ambient simplex vertices. -/
private theorem projected_point_lift (U V : Set E) {u e : E} (vne : V.Nonempty)
    (inside : project e u∈convInterior (project e '' (U∪V))) :
    ∀ᶠ t : ℝ in atTop,u∈above (-e) (convexHull ℝ (U∪translate V (t • e))) := by
  obtain ⟨v,hv⟩ := vne
  obtain ⟨z,hz,a,ha,al,eq⟩ := positive_weight (project e v) inside
  have hz' : z∈project e '' convexHull ℝ (U∪V) := by
    change z∈(project e).toLinearMap '' convexHull ℝ (U∪V)
    rw [(project e).toLinearMap.image_convexHull]
    exact hz
  obtain ⟨y,hy,rfl⟩ := hz'
  let base := (1-a) • y+a • v
  have proj : project e u=project e base := by simpa [base] using eq
  obtain ⟨c,hc⟩ := same_project_iff.mp proj
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (c/a)] with t nonneg enough
  let K := above (-e) (convexHull ℝ (U∪translate V (t • e)))
  have yK : y∈K := hull_below_lift U V e nonneg hy
  have vK : v+t • e∈K := above_base _ _ (subset_convexHull _ _ (Or.inr ⟨v,hv,rfl⟩))
  have zK := convex_above (-e) (convex_convexHull ℝ _) yK vK (sub_nonneg.mpr al.le) ha.le
    (show 1-a+a=1 by ring)
  have bound : 0≤a*t-c := by have := (div_le_iff₀ ha).mp enough; nlinarith
  have result := above_more zK bound
  change _∈_ at result
  convert result using 1
  rw [hc]
  dsimp only [base]
  module

/-- Lemma 7(b). The projected interior uses the ordinary topology of the
orthogonal subspace, and the resulting interior is taken in the ambient space. -/
theorem projected_lift (U V : Set E) {u e : E} (vne : V.Nonempty)
    (inside : project e u∈convInterior (project e '' (U∪V))) :
    ∀ᶠ t : ℝ in atTop,u∈interior (above (-e) (convexHull ℝ (U∪translate V (t • e)))) := by
  let P := (project e) ⁻¹' convInterior (project e '' (U∪V))
  have po : IsOpen P := isOpen_interior.preimage (project e).continuous
  obtain ⟨b,ub,sub⟩ := exists_mem_interior_convexHull_affineBasis (po.mem_nhds inside)
  have each (i) := projected_point_lift U V (u:=b i) (e:=e) vne
    (sub (subset_convexHull _ _ (mem_range_self i)))
  have all : ∀ᶠ t : ℝ in atTop, ∀ i,b i∈above (-e) (convexHull ℝ (U∪translate V (t • e))) := by
    rw [Filter.eventually_all]; exact each
  filter_upwards [all] with t h
  apply interior_mono _ ub
  exact convexHull_min (range_subset_iff.mpr h) (convex_above _ (convex_convexHull ..))

end
end ConvexHoles
