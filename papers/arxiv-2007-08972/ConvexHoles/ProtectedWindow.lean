import ConvexHoles.WedgeTruncation
import ConvexHoles.ReflexReplacement
import ConvexHoles.WedgeOrder

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Six left points can be retained while protecting one specified point,
the center and all forward rays of a small fan. Any divided pentagon of
the resulting configuration yields one in the original configuration. -/
theorem protected_six_window {A B : Finset (Space 2)} {c u : Space 2} (gp : GeneralPosition (A∪B))
    (ca : c∈A) (ua : u∈A) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (inj : Set.InjOn (fun x : Space 2=>x 0) (A:Set _)) (size : 6≤A.card)
    (short : (forwardRays A c).card≤3) :
    ∃ C⊆A,C.card=6 ∧ u∈C ∧ (∀a∈A,c 0≤a 0 → a∈C) ∧
      ((dividedHoles C B).Nonempty → (dividedHoles A B).Nonempty) := by
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  let E := A.erase u
  have num : 5≤E.card := by dsimp [E]; rw [card_erase_of_mem ua]; omega
  have neginj : Set.InjOn (-L) (E:Set _) := by
    intro x xE y yE eq
    exact inj (mem_erase.mp xE).2 (mem_erase.mp yE).2 (neg_inj.mp eq)
  obtain ⟨r,number,_⟩ := initial_right_cut ∅ E (-L) (by simp) neginj 5 (by decide) num
  let D := E.filter (fun x=> -L x≤r)
  have dnum : D.card=5 := number
  let K : Set (Space 2) := L ⁻¹' Set.Ici (-r)
  let W := K ∪ {u}
  have kiff (x) : x∈K ↔ -L x≤r := by change -r≤L x ↔ _; constructor <;> intro h <;> linarith
  have cK : c∈K := by
    by_contra outside
    have low : L c < -r := lt_of_not_ge outside
    have sub : D⊆forwardRays A c := by
      intro x hit
      obtain ⟨e,ge⟩ := mem_filter.mp hit
      exact mem_filter.mpr ⟨(mem_erase.mp e).2,low.trans_le ((kiff x).mpr ge)⟩
    have := card_le_card sub
    omega
  have bK (b) (bb : b∈B) : b∈K := (show -r≤L c from cK).trans ((sep c ca b bb).le)
  have wu : u∈W := Or.inr rfl
  have bw : B.filter (·∈W)=B := filter_eq_self.mpr (fun x hx=>Or.inl (bK x hx))
  have keep : A.filter (·∈W)=insert u D := by
    ext x
    by_cases eq : x=u
    · subst x; simp [ua,wu]
    · simp [D,E,W,eq,kiff]
  have outside : u∉D := fun h=>(mem_erase.mp (mem_filter.mp h).1).1 rfl
  refine ⟨A.filter (·∈W),filter_subset ..,by rw [keep,card_insert_of_notMem outside,dnum],
    mem_filter.mpr ⟨ua,wu⟩,fun x xa ge=>mem_filter.mpr ⟨xa,Or.inl ((show -r≤L c from cK).trans ge)⟩,?_⟩
  rintro ⟨H,hit⟩
  have localH : H∈dividedHoles (A.filter (·∈W)) (B.filter (·∈W)) := by rwa [bw]
  obtain ⟨piece,ah,_⟩ := mem_filter.mp localH
  have subset := (mem_holes.mp piece).2.1
  have allW (x) (xm : x∈H) : x∈W := (mem_union.mp (subset xm)).elim
    (fun hit=>(mem_filter.mp hit).2) (fun hit=>(mem_filter.mp hit).2)
  obtain ⟨x,mem⟩ := ah
  have choice : ∃x∈H,x∈A ∧ ∀y∈H.erase x,y≠u := by
    by_cases on : u∈H
    · exact ⟨u,on,ua,fun y yh=>(mem_erase.mp yh).1⟩
    · exact ⟨x,(mem_inter.mp mem).1,(mem_filter.mp (mem_inter.mp mem).2).1,
        fun y yh eq=>on (eq ▸ (mem_erase.mp yh).2)⟩
  obtain ⟨a,am,aa,clear⟩ := choice
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun z za zb=>(sep z za z zb).false)
  apply reflex_apex_replacement gp W _ am aa dis _ (fun _ z zb _=>Or.inl (bK z zb))
  · convert localH using 1
    congr 2
  have sub : ((H.erase a : Finset _):Set _)⊆K := by
    intro y ym
    exact (allW y (mem_erase.mp ym).2).resolve_right (clear y ym)
  exact (convexHull_min sub ((convex_Ici _).linear_preimage L)).trans Set.subset_union_left

end
end ConvexHoles
