import ConvexHoles.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

namespace ConvexHoles
open Set Metric
open scoped Classical Topology
noncomputable section
variable {d : ℕ}

private theorem proper_complement_dense (s : AffineSubspace ℝ (Space d)) (h : s≠⊤) :
    Dense ((s : Set (Space d))ᶜ) := by
  apply interior_eq_empty_iff_dense_compl.mp
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hn
  have top := isOpen_interior.affineSpan_eq_top hn
  apply h
  apply top_unique
  rw [←top]
  exact affineSpan_le.mpr interior_subset

/-- Avoid all proper affine spans determined by the already selected points. -/
private theorem choose_outside_spans (T : Finset (Space d)) (O : Set (Space d))
    (op : IsOpen O) (ne : O.Nonempty) :
    ∃ x∈O, ∀ S⊆T, affineSpan ℝ (S : Set (Space d))≠⊤ → x∉affineSpan ℝ (S : Set (Space d)) := by
  let bad := T.powerset.filter fun S : Finset (Space d) => affineSpan ℝ (S : Set (Space d))≠⊤
  let avoid (s : ↥bad) : Set (Space d) := ((affineSpan ℝ (s.val : Set (Space d))) : Set (Space d))ᶜ
  have dense : Dense (⋂ s, avoid s) :=
    dense_iInter_of_isOpen (fun _ => AffineSubspace.closed_of_finiteDimensional _ |>.isOpen_compl)
      (fun s => proper_complement_dense _ (Finset.mem_filter.mp s.property).2)
  obtain ⟨x,xo,xavoids⟩ := dense.inter_open_nonempty O op ne
  refine ⟨x,xo,fun S st proper => ?_⟩
  exact (mem_iInter.mp xavoids) ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr st,proper⟩⟩

private theorem proper_of_small_rank (s : AffineSubspace ℝ (Space d))
    (small : Module.finrank ℝ s.direction<d) : s≠⊤ := by
  intro eq
  rw [eq,AffineSubspace.direction_top,finrank_top] at small
  exact (not_lt_of_ge (le_of_eq (finrank_euclideanSpace_fin (𝕜:=ℝ)).symm)) small

private theorem insert_generalPosition (T : Finset (Space d)) (hT : GeneralPosition T) (x : Space d)
    (free : ∀ S⊆T, affineSpan ℝ (S : Set (Space d))≠⊤ → x∉affineSpan ℝ (S : Set (Space d))) :
    GeneralPosition (insert x T) := by
  intro s small
  let S := T.filter (·∈s)
  have old := hT s small
  rw [Finset.filter_insert]
  split_ifs with xs
  · apply (Finset.card_insert_le ..).trans
    have bound : S.card≤Module.finrank ℝ s.direction := by
      by_contra! strict
      have pos : 0<S.card := by omega
      have sn := Finset.card_pos.mp pos
      let L := affineSpan ℝ (S : Set (Space d))
      have span : L≤s := affineSpan_le.mpr fun z hz => (Finset.mem_filter.mp hz).2
      have near : x∉L := free S (Finset.filter_subset ..)
        (fun top => proper_of_small_rank s small (top_unique (top ▸ span)))
      have lt : L<s := span.lt_of_ne (fun e => near (e ▸ xs))
      have dim := Submodule.finrank_lt_finrank_of_lt
        (AffineSubspace.direction_lt_of_nonempty lt (sn.to_set.affineSpan ℝ))
      have members : S⊆T.filter (·∈L) := fun z hz => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1,subset_affineSpan ℝ _ hz⟩
      have smallL : Module.finrank ℝ L.direction<d := dim.trans small
      have le := (Finset.card_le_card members).trans (hT L smallL)
      omega
    exact Nat.add_le_add_right bound _
  · exact old

/-- Extend a finite general-position configuration while meeting any prescribed
open neighborhood, keeping the new point distinct from all earlier choices. -/
private theorem extend_in_open (hd : 0<d) (T : Finset (Space d)) (gp : GeneralPosition T)
    (O : Set (Space d)) (op : IsOpen O) (ne : O.Nonempty) :
    ∃ x∈O, x∉T ∧ GeneralPosition (insert x T) := by
  obtain ⟨x,xo,free⟩ := choose_outside_spans T O op ne
  refine ⟨x,xo,?_,insert_generalPosition T gp x free⟩
  intro xt
  have sp : affineSpan ℝ (({x} : Finset (Space d)) : Set (Space d))≠⊤ := by
    apply proper_of_small_rank
    rw [Finset.coe_singleton,direction_affineSpan,vectorSpan_singleton,finrank_bot]
    exact hd
  exact free {x} (Finset.singleton_subset_iff.mpr xt) sp
    (subset_affineSpan ℝ _ (Finset.mem_singleton_self x))

theorem general_position_approximation {I : Type*} [Fintype I] (hd : 0<d) (p : I → Space d)
    {r : ℝ} (hr : 0<r) : ∃ g : I ↪ Space d, GeneralPosition (Finset.univ.map g) ∧
      ∀ i, dist (g i) (p i)<r := by
  classical
  have choose (S : Finset I) : ∃ f : I → Space d, GeneralPosition (S.image f) ∧
      Set.InjOn f (S : Set I) ∧ ∀ i∈S, dist (f i) (p i)<r := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨p,?_,by simp,by simp⟩
      intro s _
      simp
    | @insert i S hi ih =>
      obtain ⟨f,gp,inj,within⟩ := ih
      obtain ⟨x,xo,xn,gp'⟩ := extend_in_open hd (S.image f) gp (ball (p i) r) isOpen_ball
        ⟨p i,mem_ball_self hr⟩
      let g := Function.update f i x
      have center : g i=x := Function.update_self ..
      have keep {j : I} (hj : j∈S) : g j=f j := Function.update_of_ne (by rintro rfl; exact hi hj) ..
      have image : S.image g=S.image f := Finset.image_congr fun j hj => keep hj
      refine ⟨g,?_,?_,?_⟩
      · simpa [Finset.image_insert,image,g] using gp'
      · intro a ha b hb eq
        simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at ha hb
        rcases ha with rfl|aS <;> rcases hb with rfl|bS
        · rfl
        · have h := eq
          rw [keep bS,center] at h
          exact (xn (h ▸ Finset.mem_image_of_mem f bS)).elim
        · have h := eq.symm
          rw [keep aS,center] at h
          exact (xn (h ▸ Finset.mem_image_of_mem f aS)).elim
        · exact inj aS bS ((keep aS).symm.trans (eq.trans (keep bS)))
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|mem
        · simpa [g] using xo
        · simpa only [keep mem] using within j mem
  obtain ⟨f,gp,inj,within⟩ := choose Finset.univ
  let g : I ↪ Space d := ⟨f,fun _ _ e => inj (Finset.mem_univ _) (Finset.mem_univ _) e⟩
  exact ⟨g,by simpa [Finset.map_eq_image,g] using gp,fun i => within i (Finset.mem_univ _)⟩

end
end ConvexHoles
