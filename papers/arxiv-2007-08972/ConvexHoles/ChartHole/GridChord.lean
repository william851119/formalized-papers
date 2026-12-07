import ConvexHoles.ChartHole.GridFork
import ConvexHoles.ChartHole.CombSides

namespace ConvexHoles
open Set Finset
open scoped Classical
noncomputable section

private def columnProbe {d : ℕ} (j : Fin d) (base : Space (d+1)) (r z : ℝ) : Space (d+1) :=
  appendHeight (WithLp.toLp 2 (fun i => if i=j then r else base i.castSucc)) z

@[simp] private theorem probe_first {d : ℕ} (j i : Fin d) (base : Space (d+1)) (r z : ℝ) :
    columnProbe j base r z i.castSucc = if i=j then r else base i.castSucc := by
  simp [columnProbe]

@[simp] private theorem probe_last {d : ℕ} (j : Fin d) (base : Space (d+1)) (r z : ℝ) :
    columnProbe j base r z (Fin.last d) = z := by simp [columnProbe]

/-- The positive coefficient on an opposite column is large enough to clear
the entire height range of a child. The other horizontal coordinates are held fixed. -/
theorem SplitData.column_mass {d : ℕ} {L R : Finset (Space (d+1))} (D : SplitData d L R)
    (prism : D.LowerPrism) (j : Fin d) {a u v : Space (d+1)}
    (ha : a ∈ L ∪ R) (hu : u ∈ L ∪ R) (hv : v ∈ L ∪ R)
    {s : ℝ} (sp : 0<s) (s1 : s<1)
    (eq : u j.castSucc=(1-s)*a j.castSucc+s*v j.castSucc)
    (ne_ : a j.castSucc ≠ v j.castSucc) : D.H < s*D.t := by
  let P := columnProbe j a
  let A := P (a j.castSucc) 0
  let B := P (v j.castSucc) D.t
  let U := P (u j.castSucc) (s*D.t)
  have coord (p : Space (d+1)) (hp : p∈L∪R) (z : ℝ) (i : Fin d) :
      P (p j.castSucc) z i.castSucc ∈ D.ranges i := by
    by_cases h : i=j
    · subst i
      simpa [P] using D.coord p hp j
    · simpa [P,h] using D.coord a ha i
  have mix : (1-s) • A + s • B = U := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [A,B,U,P]
    · by_cases hj : i=j
      · subst i
        simpa [A,B,U,P] using eq.symm
      · simp [A,B,U,P,hj]
        ring
  by_contra! bound
  have inside : U ∈ convexHull ℝ (({A} : Set _)∪{B}) := by
    rw [←mix]
    apply (convex_convexHull ℝ _)
    · exact subset_convexHull ℝ _ (Or.inl rfl)
    · exact subset_convexHull ℝ _ (Or.inr rfl)
    · linarith
    · exact sp.le
    · ring
  have ly : U ∈ above (axis d) (convexHull ℝ (({A} : Finset _) : Set _)) := by
    apply prism 0 {A} {B}
    · intro p hp i
      rcases mem_union.mp hp with ap|bp
      · exact mem_singleton.mp ap ▸ coord a ha 0 i
      · exact mem_singleton.mp bp ▸ coord v hv D.t i
    · simp [A,P]
    · simp [B,P]
    · exact coord u hu _
    · simpa [U,P] using bound
    · simpa only [coe_singleton] using inside
  obtain ⟨q,hq,t,_,ep⟩ := ly
  have qa : q = A := by simpa using hq
  subst q
  have z := congrArg (fun w : Space (d+1) => w j.castSucc) ep
  have same : u j.castSucc=a j.castSucc := by simpa [U,A,P,axis,Fin.castSucc_ne_last] using z
  have prod : s*(v j.castSucc-a j.castSucc)=0 := by linarith only [eq,same]
  exact ne_ (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left sp.ne')).symm

theorem SplitData.chord_of_lowerPrism {k : ℕ} {L R : Finset (Space ((k+1)+1))}
    (D : SplitData (k+1) L R) (prism : D.LowerPrism) (b : Bool)
    {a u v : Space ((k+1)+1)} (ha : a ∈ (if b then L else R))
    (hu : u ∈ (if b then L else R)) (hv : v ∈ (if b then R else L))
    (s : ℝ) (sp : 0<s) (s1 : s<1)
    (eq : combX (k+1) u=(1-s)*combX (k+1) a+s*combX (k+1) v)
    (ne_ : combX (k+1) a ≠ combX (k+1) v) :
    combZ (k+1) b u < (1-s)*combZ (k+1) b a+s*combZ (k+1) b v := by
  have bounds (ha' : a∈L∪R) (hu' : u∈L∪R) (hv' : v∈L∪R) : D.H<s*D.t :=
    D.column_mass prism 0 ha' hu' hv' sp s1 eq ne_
  cases b
  · change a∈R at ha
    change u∈R at hu
    change v∈L at hv
    have mass := bounds (mem_union_right L ha) (mem_union_right L hu) (mem_union_left R hv)
    have hb := (D.upper a ha).2
    have hl := (D.lower v hv).2
    have ht := (D.upper u hu).1
    change -(u (Fin.last (k+1))) < (1-s)* -(a (Fin.last (k+1))) + s* -(v (Fin.last (k+1)))
    nlinarith only [mass,ht,mul_nonneg (sub_nonneg.mpr s1.le) (sub_nonneg.mpr hb),
      mul_nonneg sp.le (sub_nonneg.mpr hl)]
  · change a∈L at ha
    change u∈L at hu
    change v∈R at hv
    have mass := bounds (mem_union_left R ha) (mem_union_left R hu) (mem_union_right L hv)
    have hb := (D.lower a ha).1
    have hl := (D.upper v hv).1
    have ht := (D.lower u hu).2
    change u (Fin.last (k+1)) < (1-s)*a (Fin.last (k+1)) + s*v (Fin.last (k+1))
    nlinarith only [mass,ht,mul_nonneg (sub_nonneg.mpr s1.le) (sub_nonneg.mpr hb),
      mul_nonneg sp.le (sub_nonneg.mpr hl)]

end
end ConvexHoles
