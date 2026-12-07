import ConvexHoles.ProjectedLift

namespace ConvexHoles
open Set Filter
open scoped Classical Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def shifted (V : Finset E) (v : E) : Finset E := V.image fun x => x+v

@[simp] theorem coe_shifted (V : Finset E) (v : E) : (shifted V v : Set E)=translate (V : Set E) v := by
  simp only [shifted,Finset.coe_image,translate]

def GoodHeight (U V : Finset E) (e : E) (t : ℝ) : Prop :=
  ∀ A⊆U, ∀ B⊆V, B.Nonempty → ∀ u∈U,
    (u∈interior (above e (convexHull ℝ (A : Set E))) →
      u∈convInterior ((A : Set E)∪translate (B : Set E) (t • e))) ∧
    (project e u∈convInterior (project e '' ((A : Set E)∪(B : Set E))) →
      u∈interior (above (-e) (convexHull ℝ ((A : Set E)∪translate (B : Set E) (t • e)))))

private theorem eventually_goodHeight (U V : Finset E) (e : E) :
    ∀ᶠ t : ℝ in atTop, GoodHeight U V e t := by
  let single (a : ↥U.powerset) (b : ↥V.powerset) (u : ↥U) (t : ℝ) := b.val.Nonempty →
    (u.val∈interior (above e (convexHull ℝ (a.val : Set E))) →
      u.val∈convInterior ((a.val : Set E)∪translate (b.val : Set E) (t • e))) ∧
    (project e u.val∈convInterior (project e '' ((a.val : Set E)∪(b.val : Set E))) →
      u.val∈interior (above (-e) (convexHull ℝ ((a.val : Set E)∪translate (b.val : Set E) (t • e)))))
  have each (a : ↥U.powerset) (b : ↥V.powerset) (u : ↥U) : ∀ᶠ t : ℝ in atTop,single a b u t := by
    by_cases bn : b.val.Nonempty
    · have bla : ∀ᶠ t : ℝ in atTop,
          u.val∈interior (above e (convexHull ℝ (a.val : Set E))) →
          u.val∈convInterior ((a.val : Set E)∪translate (b.val : Set E) (t • e)) := by
        by_cases h : u.val∈interior (above e (convexHull ℝ (a.val : Set E)))
        · exact (cone_approximation bn h).mono fun t ht _ => ht
        · exact Eventually.of_forall fun _ z => (h z).elim
      have blb : ∀ᶠ t : ℝ in atTop,
          project e u.val∈convInterior (project e '' ((a.val : Set E)∪(b.val : Set E))) →
          u.val∈interior (above (-e) (convexHull ℝ ((a.val : Set E)∪translate (b.val : Set E) (t • e)))) := by
        by_cases h : project e u.val∈convInterior (project e '' ((a.val : Set E)∪(b.val : Set E)))
        · exact (projected_lift _ _ bn h).mono fun t ht _ => ht
        · exact Eventually.of_forall fun _ z => (h z).elim
      exact (bla.and blb).mono fun _ z _ => z
    · exact Eventually.of_forall fun _ hb => (bn hb).elim
  have all : ∀ᶠ t : ℝ in atTop, ∀ a b u,single a b u t := by
    simp only [Filter.eventually_all]; exact each
  filter_upwards [all] with t ht A a B b bn u hu
  exact ht ⟨A,Finset.mem_powerset.mpr a⟩ ⟨B,Finset.mem_powerset.mpr b⟩ ⟨u,hu⟩ bn

/-- A common threshold for both orientations of the fixed axis. -/
theorem lemma_seven (U V : Finset E) (e : E) (_he : e≠0) :
    ∃ t₀ : ℝ, ∀ t≥t₀, GoodHeight U V e t ∧ GoodHeight U V (-e) t :=
  eventually_atTop.mp ((eventually_goodHeight U V e).and (eventually_goodHeight U V (-e)))

def farHeight (U V : Finset E) (e : E) : ℝ :=
  Classical.choose (eventually_atTop.mp ((eventually_goodHeight U V e).and (eventually_goodHeight U V (-e))))

theorem farHeight_spec (U V : Finset E) (e : E) {t : ℝ} (h : farHeight U V e≤t) :
    GoodHeight U V e t ∧ GoodHeight U V (-e) t :=
  Classical.choose_spec (eventually_atTop.mp ((eventually_goodHeight U V e).and (eventually_goodHeight U V (-e)))) t h

theorem project_axis (e : E) : project e e=0 :=
  Submodule.orthogonalProjection_eq_zero_iff.mpr (by
    rw [Submodule.orthogonal_orthogonal]; exact Submodule.mem_span_singleton_self _)

private theorem project_shift (e : E) (t : ℝ) (V : Set E) :
    project e '' translate V (t • e)=project e '' V := by
  ext x
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,by simp [project_axis]⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v+t • e,⟨v,hv,rfl⟩,by simp [project_axis]⟩

theorem lift_half_of_goodHeight (U V S : Finset E) (e : E) {t : ℝ}
    (ok : GoodHeight U V e t) (sub : S⊆U∪shifted V (t • e))
    (u : E) (hu : u∈U) (hit : (S∩shifted V (t • e)).Nonempty)
    (inside : project e u∈convInterior (project e '' (S : Set E))) :
    u∈interior (above (-e) (convexHull ℝ (S : Set E))) := by
  let A := S∩U
  let B := V.filter fun v => v+t • e∈S
  have eq : S=A∪shifted B (t • e) := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp (sub hx) with xu|xv
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,xu⟩)
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp xv
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hx⟩,rfl⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with xa|xb
      · exact (Finset.mem_inter.mp xa).1
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp xb
        exact (Finset.mem_filter.mp hv).2
  have seteq : (S : Set E)=(A : Set E)∪translate (B : Set E) (t • e) := by
    conv_lhs => rw [eq]
    simp only [Finset.coe_union,coe_shifted]
  have bn : B.Nonempty := by
    obtain ⟨x,hx⟩ := hit
    obtain ⟨xs,xv⟩ := Finset.mem_inter.mp hx
    obtain ⟨v,vv,rfl⟩ := Finset.mem_image.mp xv
    exact ⟨v,Finset.mem_filter.mpr ⟨vv,xs⟩⟩
  have pA : project e u∈convInterior (project e '' ((A : Set E)∪(B : Set E))) := by
    rwa [seteq,image_union,project_shift,←image_union] at inside
  have lift := (ok A Finset.inter_subset_right B (Finset.filter_subset ..) bn u hu).2 pA
  rwa [←seteq] at lift


/-- Lemma 8 uses the two successive thresholds and the projected interior
of S in the orthogonal subspace. -/
theorem lemma_eight (U V W S : Finset E) (e : E) {t t' : ℝ}
    (ht : farHeight U V e≤t) (ht' : farHeight (U∪shifted V (t • e)) W e≤t')
    (sub : S⊆U∪shifted V (t • e)) (u : E) (hu : u∈U)
    (hit : (S∩shifted V (t • e)).Nonempty)
    (inside : project e u∈convInterior (project e '' (S : Set E))) :
    ∀ w∈shifted W (-(t' • e)), u∈convInterior (insert w (S : Set E)) := by
  have lift := lift_half_of_goodHeight U V S e (farHeight_spec U V e ht).1 sub u hu hit inside
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  have h := ((farHeight_spec _ W e ht').2 S sub {v} (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v) u (Finset.mem_union_left _ hu)).1 lift
  simpa only [Finset.coe_singleton,translate,image_singleton,union_singleton,smul_neg] using h

end
end ConvexHoles
