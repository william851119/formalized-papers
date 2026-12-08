import TightJoints.SetTheory.ConstructionsConstants

namespace TightJoints.SetTheory
open KKEntropy.Higher Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private def graphColor (F : Fin 3→Finset (Finset V)) (E : Finset V) : Option (Fin 3) :=
  if h : ∃i,E∈F i then some h.choose else none

omit [Fintype V] in
private theorem graphColor_eq {F : Fin 3→Finset (Finset V)}
    (dis : Pairwise (fun i j => Disjoint (F i) (F j))) (E : Finset V) (i : Fin 3) :
    graphColor F E=some i ↔ E∈F i := by
  unfold graphColor
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro mem; by_contra ne; exact disjoint_left.mp (dis ne) h.choose_spec mem
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun mem => h ⟨i,mem⟩

/-- The √2 upper bound for disjoint edge families follows directly from
the sharp rainbow-triangle theorem for simple three-colored graphs. -/
theorem disjoint_triangle_bound {J : Finset (Finset V)} {F : Fin 3→Finset (Finset V)}
    (sys : JointSystem (fun _ : Fin 3=>1) (fun _=>1) 0 J F)
    (dis : Pairwise (fun i j => Disjoint (F i) (F j))) :
    (J.card:ℝ)^2≤2*∏i:Fin 3,((F i).card:ℝ) := by
  let C := graphColor F
  have dim : dimension (fun _ : Fin 3 => 1) (fun _=>1)=3 := by simp [dimension]
  have eqEdge (i : Fin 3) : edges C i=F i := by
    ext E
    rw [mem_edges,graphColor_eq dis]
    exact ⟨And.right,fun m => ⟨by simpa [dim] using sys.1 i E m,m⟩⟩
  have sub : J⊆cliques C := by
    intro P mem
    obtain ⟨size,E,picked,_⟩ := sys.2 P mem
    refine (mem_cliques C P).mpr ⟨by simpa [dim] using size,fun i => ?_⟩
    let a : Slot (fun _ : Fin 3=>1) := ⟨i,0⟩
    obtain ⟨sel,inP,one⟩ := picked a
    obtain ⟨v,sv⟩ := card_eq_one.mp one
    have vmem := (mem_sdiff.mp (sv.symm ▸ mem_singleton_self v)).1
    have eq : P.erase v=E a := by ext w; have h := Finset.ext_iff.mp sv w; grind
    exact ⟨v,vmem,(graphColor_eq dis _ _).mpr (eq.symm ▸ sel)⟩
  have bound := link_count 3 (by decide) C
  norm_num [linkConstant,prod_range_succ,eqEdge] at bound
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card sub)) 2).trans bound

/-- With the single-color convention of [5], the least possible constant
for three line classes is exactly √2. -/
theorem disjoint_triangle_constant :
    IsLeast {C : ℝ | 0≤C ∧ ∀ (W : Type) [Fintype W] [DecidableEq W]
      (J : Finset (Finset W)) (F : Fin 3→Finset (Finset W)),
      JointSystem (fun _ : Fin 3=>1) (fun _=>1) 0 J F →
      Pairwise (fun i j => Disjoint (F i) (F j)) →
      (J.card:ℝ)^2 ≤ C^2*∏i:Fin 3,((F i).card:ℝ)} (Real.sqrt 2) := by
  constructor
  · refine ⟨Real.sqrt_nonneg _,fun W _ _ J F sys dis => ?_⟩
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    exact disjoint_triangle_bound sys dis
  · intro C h
    have count := h.2 (Fin 1 × Fin 4) _ _ (K4.colored_system 1) (fun _ _ ne=>K4.flats_disjoint (by decide) ne)
    norm_num [K4.joints_card,K4.flats_card] at count
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) h.1).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    linarith only [count]

end
end TightJoints.SetTheory
