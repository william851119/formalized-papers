import ConvexHoles.CriticalLinearTransport
import ConvexHoles.CriticalReduction
import ConvexHoles.HexagonMatching
import ConvexHoles.WedgeOrder

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The two conclusions of Propositions 21 and 22 in vertical separating
coordinates. Each comparison applies when its specified color contributes
exactly two boundary vertices to the union. -/
def CriticalComparisons : Prop :=
  ∀ A B : Finset (Space 2), GeneralPosition (A∪B) →
    (∀a∈A,∀b∈B,a 0<b 0) → Set.InjOn (fun x : Space 2=>x 0) ((A∪B:Finset _):Set _) →
    6≤A.card → 6≤B.card → ¬ConvexPosition A → ¬ConvexPosition B → CriticalSplit A B →
    ¬(dividedHoles A B).Nonempty →
    ((outerIn A B).card=2 → B.card<A.card) ∧ ((outerIn B A).card=2 → B.card≤A.card)

private theorem swap_critical {A B : Finset (Space 2)} (crit : CriticalSplit A B) :
    CriticalSplit B A := by
  intro x m ex
  exact (crit x (by simpa [union_comm] using m) (by simpa [union_comm] using ex)).symm

private theorem two_in_one_color {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (dis : Disjoint A B) (ha : 6≤A.card) (hb : 6≤B.card) (na : ¬ConvexPosition A)
    (nb : ¬ConvexPosition B) (crit : CriticalSplit A B) :
    (outerIn A B).card=2 ∨ (outerIn B A).card=2 := by
  obtain ⟨c,ca,inner,_⟩ := rightmost_inner na
  have inside : c∈Hexagon.core (A∪B) := by
    refine mem_sdiff.mpr ⟨mem_union_left B ca,?_⟩
    intro boundary
    apply inner
    exact inter_extremePoints_subset_extremePoints_of_subset
      (convexHull_mono (𝕜:=ℝ) (coe_subset.mpr (Finset.subset_union_left (s₁:=A) (s₂:=B))))
      ⟨subset_convexHull ℝ _ ca,(mem_filter.mp boundary).2⟩
  have three := Hexagon.layer_card_of_core gp (Finset.Subset.refl (A∪B)) ⟨c,inside⟩
  have partition : Hexagon.layer (A∪B)=outerIn A B ∪ outerIn B A := by
    ext x
    simp only [Hexagon.layer,outerIn,mem_filter,mem_union,union_comm B A]
    tauto
  rw [partition] at three
  have bound := card_union_le (outerIn A B) (outerIn B A)
  have first := critical_outer_card gp dis crit (by omega) na nb
  have second := critical_outer_card (by simpa [union_comm] using gp) dis.symm
    (swap_critical crit) (by omega) nb na
  omega

private theorem comparisons_of_separation (counts : CriticalComparisons)
    {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B)) (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,L a<L b) (ha : 6≤A.card) (hb : 6≤B.card) (na : ¬ConvexPosition A)
    (nb : ¬ConvexPosition B) (crit : CriticalSplit A B) (no : ¬(dividedHoles A B).Nonempty) :
    ((outerIn A B).card=2 → B.card<A.card) ∧ ((outerIn B A).card=2 → B.card≤A.card) := by
  obtain ⟨E,inj,_,order⟩ := signature_coordinates A B (card_pos.mp (by omega))
    (card_pos.mp (by omega)) L sep
  have size (S : Finset (Space 2)) : (S.image E).card=S.card := card_image_of_injective _ E.injective
  have gpE : GeneralPosition (A.image E ∪ B.image E) := by
    rw [←Finset.image_union]
    exact generalPosition_linear_image E _ gp
  have xinj : Set.InjOn (fun x : Space 2=>x 0) ((A.image E ∪ B.image E : Finset _):Set _) := by
    rw [←Finset.image_union]
    rintro x xm y ym xy
    obtain ⟨a,aa,rfl⟩ := mem_image.mp xm
    obtain ⟨b,bb,rfl⟩ := mem_image.mp ym
    exact congrArg E (inj aa bb xy)
  have apart : ∀a∈A.image E,∀b∈B.image E,a 0<b 0 := by
    rintro a am b bm
    obtain ⟨u,ua,rfl⟩ := mem_image.mp am
    obtain ⟨v,vb,rfl⟩ := mem_image.mp bm
    exact order u ua v vb
  have result := counts (A.image E) (B.image E) gpE apart xinj (by rwa [size]) (by rwa [size])
    (fun h=>na ((convexPosition_linear_image_iff E A).mp h))
    (fun h=>nb ((convexPosition_linear_image_iff E B).mp h))
    (critical_linear_image E crit) (no_divided_holes_linear E no)
  simpa only [outer_linear_image,size] using result

/-- A large critical counterexample would have size strictly greater
than, and at most as large as, its opposite color class. -/
theorem large_critical_of_comparisons (counts : CriticalComparisons) : LargeCriticalDivided := by
  rintro A B gp ⟨L,sep⟩ ha hb na nb crit
  by_contra no
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x xa xb=>(sep x xa x xb).false)
  have first := comparisons_of_separation counts gp L sep ha hb na nb crit no
  have second := comparisons_of_separation counts (by simpa [union_comm] using gp) (-L)
    (fun b bb a aa=>neg_lt_neg (sep a aa b bb)) hb ha nb na (swap_critical crit)
    (by rwa [dividedHoles_swap])
  rcases two_in_one_color gp dis ha hb na nb crit with left|right
  · exact (first.1 left).not_ge (second.2 left)
  · exact (second.1 right).not_ge (first.2 right)

end
end ConvexHoles
