import ConvexHoles.ThreeSectorFan
import ConvexHoles.ThreeWindowTypes
import ConvexHoles.WedgeTruncation

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- Lemma 11 as used in Lemma 18(i): the first two adjacent primitive
sectors of a convex three-sector window cannot both be doubles. -/
def AdjacentDoublesExcluded (A B : Finset (Space 2)) (c : Space 2) : Prop :=
  ∀ W : Set (Space 2), ∀ fan : ThreeSectorFan A B c W,
    (B.filter (·∈planarWedge c (fan.ray 0) (fan.ray 1))).card=2 →
    (B.filter (·∈planarWedge c (fan.ray 1) (fan.ray 2))).card=2 → False

private theorem divided_holes_cut (A B : Finset (Space 2)) (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,L a<L b) (h : ℝ) :
    dividedHoles A (B.filter (fun b=>L b≤h)) ⊆ dividedHoles A B := by
  apply sub_divided Finset.Subset.rfl (filter_subset ..)
  apply holes_of_separation (union_subset_union_right (filter_subset ..)) L
  intro x hx z hz out
  have za : z∉A := fun a=>out (mem_union_left _ a)
  have zb : z∈B := (mem_union.mp hz).resolve_left za
  have high : h<L z := lt_of_not_ge (fun le=>out (mem_union_right _ (mem_filter.mpr ⟨zb,le⟩)))
  exact (mem_union.mp hx).elim (fun a=>sep x a z zb) (fun mem=>(mem_filter.mp mem).2.trans_lt high)

/-- A six-point truncation distributed over the three genuine sectors,
each of capacity two, saturates each sector. -/
private theorem six_fill_fan {A B : Finset (Space 2)} {c : Space 2} {W : Set (Space 2)}
    (fan : ThreeSectorFan A B c W) (F : Finset (Space 2)) (fb : F⊆B)
    (fw : ∀b∈F,b∈W) (six : F.card=6)
    (cap : ∀i : Fin 3,(F.filter (·∈planarWedge c (fan.ray i.castSucc) (fan.ray i.succ))).card≤2) :
    ∀i : Fin 3,(F.filter (·∈planarWedge c (fan.ray i.castSucc) (fan.ray i.succ))).card=2 := by
  let D (i : Fin 3) := F.filter (·∈planarWedge c (fan.ray i.castSucc) (fan.ray i.succ))
  have sub : F⊆D 0∪D 1∪D 2 := by
    intro x xf
    obtain ⟨i,mem,_⟩ := fan.partition x (fb xf) (fw x xf)
    have m : x∈D i := mem_filter.mpr ⟨xf,mem⟩
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ m)
    · exact mem_union_left _ (mem_union_right _ m)
    · exact mem_union_right _ m
  have a := Finset.card_le_card sub
  have b := card_union_le (D 0∪D 1) (D 2)
  have d := card_union_le (D 0) (D 1)
  change ∀i : Fin 3,(D i).card≤2 at cap
  have h₀ := cap 0
  have h₁ := cap 1
  have h₂ := cap 2
  intro i
  change (D i).card=2
  fin_cases i <;> simp only [Fin.isValue,Fin.reduceFinMk] <;> omega



/-- Lemma 11 is needed only on a true initial truncation of the right
part, with at least six right points. The finite inputs are Lemma 15. -/
theorem three_wedge_bound_of_eleven
    (four : FiniteWedgeBound 5 4 true false) (five : FiniteWedgeBound 5 5 true false)
    (six : FiniteWedgeBound 5 6 true false)
    {A B : Finset (Space 2)} {c : Space 2} (ca : c∈A)
    (gp : GeneralPosition (A∪B)) (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,L a<L b) (inj : Set.InjOn L (B : Set _))
    (none : ¬(dividedHoles A B).Nonempty)
    (eleven : ∀ h : ℝ, let D := B.filter (fun b=>L b≤h)
      6≤D.card → ¬(dividedHoles A D).Nonempty → AdjacentDoublesExcluded A D c) :
    ThreeWindowBound A B c := by
  intro a aa b ba u ua v va ac bc ab cu cv uv sub adjacent left convex windowSize
  let W := planarWedge c a b
  let J := planarWedge c u v
  let C := A.filter (·∈W)
  let D := B.filter (·∈W)
  have cs : C⊆A := filter_subset ..
  have ds : D⊆B := filter_subset ..
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x xa xb=>(sep x xa x xb).false)
  have lift := divided_holes_convex_restriction A B W (convex_planarWedge c a b)
  have noD : ¬(dividedHoles C D).Nonempty := fun hit=>none (hit.mono lift)
  have gpD := generalPosition_subset gp (union_subset_union cs ds)
  have ap (x) (xa : x∈C) (y) (yb : y∈D) := sep x (cs xa) y (ds yb)
  have apex : c∈C := mem_filter.mpr ⟨ca,(wedge_vertices ..).1⟩
  have getCap (K : Finset (Space 2)) (kd : K⊆D) (lo : 4≤K.card) (hi : K.card≤6)
      (noK : ¬(dividedHoles C K).Nonempty) : WedgeConclusion C K false :=
    abh_fifteen_of_certificates four five six C K (generalPosition_subset gpD (union_subset_union_right kd))
      left lo hi convex L (fun x xa y yb=>ap x xa y (kd yb)) noK
  by_contra! rich
  have eqJ : D.filter (·∈J)=B.filter (·∈J) := by
    ext x
    simp only [D,mem_filter]
    exact ⟨fun ⟨⟨m,_⟩,j⟩=>⟨m,j⟩,fun ⟨m,j⟩=>⟨⟨m,sub j⟩,j⟩⟩
  have richD : 3≤(D.filter (·∈J)).card := by rw [eqJ]; exact rich
  by_cases atMost : D.card≤6
  · have cap := getCap D Finset.Subset.rfl windowSize atMost noD
    have bound := cap c apex u (mem_filter.mpr ⟨ua,sub (wedge_vertices c u v).2.1⟩)
      v (mem_filter.mpr ⟨va,sub (wedge_vertices c u v).2.2⟩) cu cv uv (fun x hx=>adjacent x (cs hx)) (by simp)
    change (D.filter (·∈J)).card≤2 at bound
    omega
  obtain ⟨h,count,initial⟩ := initial_right_cut C D L ap (inj.mono ds) 6 (by decide) (by omega)
  let E := B.filter (fun x=>L x≤h)
  let F := D.filter (fun x=>L x≤h)
  have eb : E⊆B := filter_subset ..
  have fd : F⊆D := filter_subset ..
  have fe : F⊆E := fun x hx=>mem_filter.mpr ⟨ds (fd hx),(mem_filter.mp hx).2⟩
  have fcard : F.card=6 := count
  have cap := getCap F fd (by omega) (by omega) (fun yes=>noD (yes.mono initial))
  obtain ⟨fan⟩ := three_sector_fan gp dis ca aa ba ac.symm bc.symm ab left convex
  let R (i : Fin 3) := planarWedge c (fan.ray i.castSucc) (fan.ray i.succ)
  have rmem (i : Fin 4) (xw : fan.ray i∈W) : fan.ray i∈C := mem_filter.mpr ⟨fan.ray_mem i,xw⟩
  have small (i : Fin 3) : (F.filter (·∈R i)).card≤2 :=
    cap c apex (fan.ray i.castSucc) (rmem _ (fan.inside i (wedge_vertices ..).2.1))
      (fan.ray i.succ) (rmem _ (fan.inside i (wedge_vertices ..).2.2))
      (fan.ray_ne _).symm (fan.ray_ne _).symm (fan.ray.injective.ne (Fin.castSucc_lt_succ).ne)
      (fun x hx=>fan.clean i x (cs hx)) (by simp)
  have full := six_fill_fan fan F (fd.trans ds) (fun x hx=>(mem_filter.mp (fd hx)).2) fcard small
  have same (i : Fin 3) : E.filter (·∈R i)=F.filter (·∈R i) := by
    ext x
    simp only [F,D,E,mem_filter]
    exact ⟨fun ⟨⟨xb,xh⟩,xj⟩=>⟨⟨⟨xb,fan.inside i xj⟩,xh⟩,xj⟩,fun ⟨⟨⟨xb,_⟩,xh⟩,xj⟩=>⟨⟨xb,xh⟩,xj⟩⟩
  have fullE (i : Fin 3) : (E.filter (·∈R i)).card=2 := (congrArg Finset.card (same i)).trans (full i)
  let fanE : ThreeSectorFan A E c W := { fan with partition := fun x hx=>fan.partition x (eb hx) }
  exact eleven h (fcard ▸ card_le_card fe) (fun hit=>none (hit.mono (divided_holes_cut A B L sep h)))
    W fanE (fullE 0) (fullE 1)



end
end ConvexHoles
