import ConvexHoles.CriticalReduction
import ConvexHoles.SignatureSmallCases
import ConvexHoles.OrderLevel

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Keep the first k points of B in an injective separating coordinate.
All points of A remain, and the retained right points form an initial segment. -/
theorem initial_right_cut (A B : Finset (Space 2)) (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,L a<L b) (inj : Set.InjOn L (B : Set _))
    (k : ℕ) (hk : 0<k) (kb : k≤B.card) :
    ∃ h : ℝ, (B.filter (fun b => L b≤h)).card=k ∧
      dividedHoles A (B.filter (fun b => L b≤h)) ⊆ dividedHoles A B := by
  let h := orderLevel B hk kb L
  obtain ⟨b,bb,hit⟩ := orderLevel_mem B hk kb L
  obtain ⟨lt,le⟩ := orderLevel_rank B hk kb L
  have exactPrefix : B.filter (fun x => L x≤h)=insert b (B.filter (fun x => L x<h)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨xb,order⟩ := mem_filter.mp hx
      rcases order.lt_or_eq with before|at_
      · exact mem_insert_of_mem (mem_filter.mpr ⟨xb,before⟩)
      · exact mem_insert.mpr (.inl (inj xb bb (at_.trans hit.symm)))
    · intro hx
      rcases mem_insert.mp hx with rfl|mem
      · exact mem_filter.mpr ⟨bb,hit.le⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp mem).1,(mem_filter.mp mem).2.le⟩
  have bOut : b∉B.filter (fun x => L x<h) := by
    intro m
    exact (mem_filter.mp m).2.ne hit
  refine ⟨h,?_,?_⟩
  · change (B.filter (fun x => L x≤h)).card=k
    change k≤(B.filter (fun x => L x≤h)).card at le
    change (B.filter (fun x => L x<h)).card<k at lt
    rw [exactPrefix,card_insert_of_notMem bOut] at le ⊢
    omega
  · let D := B.filter (fun x => L x≤h)
    apply sub_divided Subset.rfl (filter_subset ..)
    apply holes_of_separation (union_subset_union_right (filter_subset ..)) L
    intro x hx z hz out
    have za : z∉A := fun a=>out (mem_union_left _ a)
    have zb : z∈B := (mem_union.mp hz).resolve_left za
    have above : h<L z := lt_of_not_ge (fun le=>out (mem_union_right _ (mem_filter.mpr ⟨zb,le⟩)))
    exact (mem_union.mp hx).elim (fun xa=>sep x xa z zb) (fun xd=>(mem_filter.mp xd).2.trans_lt above)

/-- The three globally first right points survive a right cut retaining at
least three points of any region containing all three. -/
theorem keep_first_three {B T D : Finset (Space 2)} (L : Space 2 →ₗ[ℝ] ℝ)
    (tb : T⊆B) (three : T.card=3) (db : D⊆B) (many : 3≤D.card)
    (first : ∀ x∈T,∀ y∈B,y∉T → L x<L y)
    (h : ℝ) (cut : ∀b∈B,b∈D ↔ L b≤h) : T ⊆ D := by
  intro x xt
  by_contra absent
  have high : h<L x := lt_of_not_ge (fun low => absent ((cut x (tb xt)).mpr low))
  have sub : D ⊆ T := by
    intro y yd
    by_contra outside
    exact (first x xt y (db yd) outside).not_ge (((cut y (db yd)).mp yd).trans high.le)
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact absent (eq ▸ xt)

/-- Claim 22.5. A four-sector region has six left points. The three
globally first right points in its distinguished sector still belong to
the five-point right truncation, contradicting the six-versus-five bound. -/
theorem claim_twenty_two_five (finite : FiniteWedgeBound 6 5 false false)
    (A B : Finset (Space 2)) (gp : GeneralPosition (A∪B))
    (L : Space 2 →ₗ[ℝ] ℝ) (sep : ∀a∈A,∀b∈B,L a<L b)
    (inj : Set.InjOn L (B : Set _)) (none : ¬(dividedHoles A B).Nonempty)
    (W : Set (Space 2)) (six : (A.filter (·∈W)).card=6)
    (lift : (dividedHoles (A.filter (·∈W)) (B.filter (·∈W))).Nonempty →
      (dividedHoles A B).Nonempty)
    {c u v : Space 2} (ca : c∈A.filter (·∈W)) (ua : u∈A.filter (·∈W))
    (va : v∈A.filter (·∈W)) (cu : c≠u) (cv : c≠v) (uv : u≠v)
    (adj : ∀x∈A.filter (·∈W),x∈planarWedge c u v → x=c ∨ x=u ∨ x=v)
    (inW : planarWedge c u v ⊆ W)
    (T : Finset (Space 2)) (tb : T⊆B) (three : T.card=3)
    (inJ : ∀b∈T,b∈planarWedge c u v)
    (first : ∀x∈T,∀y∈B,y∉T → L x<L y) : (B.filter (·∈W)).card≤4 := by
  by_contra! many
  let C := A.filter (·∈W)
  let D := B.filter (·∈W)
  have cs : C⊆A := filter_subset ..
  have ds : D⊆B := filter_subset ..
  have ap (a) (ha : a∈C) (b) (hb : b∈D) := sep a (cs ha) b (ds hb)
  have five : 5≤D.card := many
  obtain ⟨h,card,initial⟩ := initial_right_cut C D L ap (inj.mono ds) 5 (by decide) five
  let F := D.filter (fun b=>L b≤h)
  have fd : F⊆D := filter_subset ..
  have sub : T⊆D := fun z tz=>mem_filter.mpr ⟨tb tz,inW (inJ z tz)⟩
  have kept : T⊆F := keep_first_three L sub three fd (by change 3≤(D.filter _).card; omega)
    (fun x xt y yd => first x xt y (ds yd)) h (by intro b hb; simp [F,hb])
  have gp' := generalPosition_subset gp (Finset.union_subset_union cs (fd.trans ds))
  have cap := abh_sixteen_of_certificate finite C F gp' six card L
    (fun a av b bv=>ap a av b (fd bv)) (fun hole=>none (lift (hole.mono initial)))
    c ca u ua v va cu cv uv adj (by simp)
  have contained : T⊆F.filter (·∈planarWedge c u v) := fun x xt=>mem_filter.mpr ⟨kept xt,inJ x xt⟩
  have := card_le_card contained
  omega

end
end ConvexHoles
