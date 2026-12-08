import ColorfulKK.Quotient

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)
variable (ne : Nonempty (Ω G)) {hr : 3≤r} (H : Extremal G) (E : ExactProperties G (Ordered.law ne) hr)

include H E in
theorem kinds (a : Ω G) (i : Fin 3) {v : V} (hv : v∈fiber G i a) :
    (G.color (G.vertex 0 a) v=G.edgeColor 0 1 a ↔ i=1) ∧
    (G.Rainbow (G.vertex 0 a) (G.vertex 1 a) v ↔ i=2) := by
  have live := G.colored a (by decide : (0:Fin 3)≠1)
  fin_cases i
  · have missing := same_missing G ne H E (mem_image_of_mem (fiber G 0) (mem_univ a)) (apex_in_fiber G a) hv
    have diff : G.color (G.vertex 0 a) v≠G.edgeColor 0 1 a := by intro h; rw [←show G.color (G.vertex 0 a) v=G.color (G.vertex 0 a) (G.vertex 1 a) from h,missing] at live; contradiction
    have falseRb : ¬G.Rainbow (G.vertex 0 a) (G.vertex 1 a) v := fun h=>by simpa [missing] using h.2.2.2.2.1
    exact ⟨iff_of_false diff (by decide),iff_of_false falseRb (by decide)⟩
  · obtain ⟨b,eq,rfl⟩ := (mem_fiber ..).mp hv
    have restEq : G.pair 0 2 a=G.pair 0 2 b := congrArg Prod.fst eq
    have ax : G.vertex 0 a=G.vertex 0 b := congrArg Prod.fst restEq
    have colorEq : G.edgeColor 0 1 a=G.edgeColor 0 1 b := congrArg Prod.fst (congrArg Prod.snd eq)
    have same : G.color (G.vertex 0 a) (G.vertex 1 b)=G.edgeColor 0 1 a := by rw [ax]; exact colorEq.symm
    exact ⟨iff_of_true same rfl,iff_of_false (fun rb=>rb.2.2.2.2.2.2.1 same.symm) (by decide)⟩
  · obtain ⟨b,eq,rfl⟩ := (mem_fiber ..).mp hv
    have restEq : G.pair 0 1 a=G.pair 0 1 b := congrArg Prod.fst eq
    have ax : G.vertex 0 a=G.vertex 0 b := congrArg Prod.fst restEq
    have ay : G.vertex 1 a=G.vertex 1 b := congrArg Prod.snd restEq
    have rb : G.Rainbow (G.vertex 0 a) (G.vertex 1 a) (G.vertex 2 b) := by rw [ax,ay]; exact G.rainbow_of_sample b
    exact ⟨iff_of_false (Ne.symm rb.2.2.2.2.2.2.1) (by decide),iff_of_true rb rfl⟩

include H E in
theorem quotient_classes (B D : Part G) (diff : B≠D) :
    let Q := quotientGraph G
    (univ.filter (fun C : Part G=>Q.color B C=Q.color B D)).card=r-2 ∧
    (Q.extensions B D).card=(r-1)*(r-2) := by
  let Q := quotientGraph G
  have live := quotient_complete G ne H E diff
  obtain ⟨a,ax,ay⟩ := edge_sample G ne H (hr:=hr) ((G.mem_directed_iff ..).mpr live)
  have bx := ax.symm ▸ representative_mem G B
  have dy := ay.symm ▸ representative_mem G D
  let Z := (edge_state G hr H ne).1
  let e := cellEquiv G ne Z hr a
  have kind (C : Part G) : (Q.color B C=Q.color B D ↔ (e.symm C).1=1) ∧
      (Q.Rainbow B D C ↔ (e.symm C).1=2) := by
    let j := e.symm C
    have cj : C.val=splitFiber G j.1 a j.2 := (congrArg Subtype.val (e.apply_symm_apply C)).symm
    let v := representative G C
    have vc : v∈C.val := representative_mem G C
    have mj : v∈fiber G j.1 a := (mem_filter.mp (cj ▸ vc : v∈splitFiber G j.1 a j.2)).1
    have ans := kinds G ne H E a j.1 mj
    rw [quotient_color G ne H E B C bx vc,quotient_color G ne H E B D bx dy,quotient_rainbow G ne H E B D C bx dy vc]
    exact ans
  have counts (i : Fin 3) := (cell_counts G ne Z (hr:=hr) i a).trans (marks_card G i a)
  constructor
  · change (univ.filter (fun C=>Q.color B C=Q.color B D)).card=r-2
    have eq := filter_congr (s:=(univ : Finset (Part G))) (fun c _=>(kind c).1)
    rw [eq]
    exact counts 1
  · change (univ.filter (fun C=>Q.Rainbow B D C)).card=_
    rw [filter_congr (s:=(univ : Finset (Part G))) (fun c _=>(kind c).2)]
    exact counts 2

include H E in
theorem quotient_counts : (quotientGraph G).PlaneCounts := by
  refine ⟨hr,?_,quotient_complete G ne H E,?_,fun B D h=>(quotient_classes G ne H E B D h).2⟩
  · rw [Fintype.card_coe]; exact parts_card G ne E
  · intro B D c col
    have diff : B≠D := by rintro rfl; rw [(quotientGraph G).loopless] at col; contradiction
    change (univ.filter (fun C=>(quotientGraph G).color B C=some c)).card=r-2
    rw [←col]; exact (quotient_classes G ne H E B D diff).1

end
end ColorfulKK.Triangle
