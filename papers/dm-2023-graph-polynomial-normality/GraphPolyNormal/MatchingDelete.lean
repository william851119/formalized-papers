import GraphPolyNormal.GraphCounts
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace GraphPolyNormal.Match
open SimpleGraph Finset Polynomial
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def edgesOn (S : Finset V) : Finset G.edgeSet := univ.filter (fun e=>e.val.toFinset⊆S)
def family (S : Finset V) := independentSets G.lineGraph (edgesOn G S)
def on (S : Finset V) := indepOn G.lineGraph (edgesOn G S)

theorem on_univ : on G univ=matchingPolynomial G := by simp [on,edgesOn,matchingPolynomial,independencePolynomial]

theorem mem_family {S : Finset V} {M : Finset G.edgeSet} : M∈family G S ↔
    (∀e∈M,∀v∈e.val,v∈S) ∧ G.lineGraph.IsIndepSet M := by
  rw [family,mem_independentSets]
  apply and_congr_left'
  exact ⟨fun h e he v hv=>(mem_filter.mp (h he)).2 (Sym2.mem_toFinset.mpr hv),
    fun h e he=>mem_filter.mpr ⟨mem_univ _,fun v hv=>h e he v (Sym2.mem_toFinset.mp hv)⟩⟩

def makeEdge {v w : V} (adj : G.Adj v w) : G.edgeSet := ⟨s(v,w),adj⟩
def nbrs (S : Finset V) (v : V) := S.filter (G.Adj v)
def edgeTo {S : Finset V} {v : V} (w : ↥(nbrs G S v)) := makeEdge G (mem_filter.mp w.prop).2

theorem mem_one {S : Finset V} {M : Finset G.edgeSet} (mem : M∈family G S) {e f : G.edgeSet}
    (he : e∈M) (hf : f∈M) {x : V} (xe : x∈e.val) (xf : x∈f.val) : e=f := by
  by_contra ne
  exact (mem_family G |>.mp mem).2 he hf ne (lineGraph_adj_iff_exists.mpr ⟨ne,x,xe,xf⟩)

private theorem erase_family_iff {S : Finset V} {v : V} {M : Finset G.edgeSet} :
    M∈family G (S.erase v) ↔ M∈family G S ∧ ∀e∈M,v∉e.val := by
  simp only [mem_family,mem_erase]
  constructor
  · rintro ⟨sub,ind⟩
    exact ⟨⟨fun e he w hw=>(sub e he w hw).2,ind⟩,fun e he hv=>(sub e he v hv).1 rfl⟩
  · rintro ⟨⟨sub,ind⟩,off⟩
    exact ⟨fun e he w hw=>⟨fun eq=>off e he (eq ▸ hw),sub e he w hw⟩,ind⟩

theorem decompose {S : Finset V} {v : V} (M : Finset G.edgeSet) (hM : M∈family G S) :
    M∈family G (S.erase v) ∨ ∃! w : ↥(nbrs G S v), edgeTo G w∈M := by
  by_cases no : ∀e∈M,v∉e.val
  · exact Or.inl ((erase_family_iff G).mpr ⟨hM,no⟩)
  push Not at no
  obtain ⟨e,em,ve⟩ := no
  obtain ⟨w,eq⟩ := Sym2.mem_iff_exists.mp ve
  have ws : w∈S := (mem_family G |>.mp hM).1 e em w (eq ▸ Sym2.mem_mk_right ..)
  have adj : G.Adj v w := show s(v,w)∈G.edgeSet by rw [←eq]; exact e.prop
  let u : nbrs G S v := ⟨w,mem_filter.mpr ⟨ws,adj⟩⟩
  have write : e=edgeTo G u := Subtype.ext eq
  refine Or.inr ⟨u,show edgeTo G u∈M by rw [←write]; exact em,?_⟩
  intro y hy
  have id := mem_one G hM hy em (Sym2.mem_mk_left v y.val) ve
  have xy := congrArg Subtype.val (id.trans write)
  exact Subtype.ext ((Sym2.eq_iff.mp xy).elim And.right (fun t=>t.2.trans t.1))

private theorem fixed_masks {S : Finset V} {v : V} (hv : v∈S) (w : nbrs G S v) :
    let e := edgeTo G w
    let T := (S.erase v).erase w.val
    (∀M∈family G S,e∈M → M.erase e∈family G T) ∧
    (∀N∈family G T,e∉N ∧ insert e N∈family G S) := by
  intro e T
  have wS := (mem_filter.mp w.prop).1
  have ev : v∈e.val := Sym2.mem_mk_left ..
  have ew : w.val∈e.val := Sym2.mem_mk_right ..
  constructor
  · intro M hm em
    obtain ⟨sub,ind⟩ := (mem_family G).mp hm
    apply (mem_family G).mpr
    refine ⟨?_,ind.mono (erase_subset ..)⟩
    intro f hf x hx
    obtain ⟨ne,fm⟩ := mem_erase.mp hf
    exact mem_erase.mpr ⟨fun h=>ne (mem_one G hm fm em hx (h ▸ ew)),mem_erase.mpr
      ⟨fun h=>ne (mem_one G hm fm em hx (h ▸ ev)),sub f fm x hx⟩⟩
  · intro N hn
    obtain ⟨sub,ind⟩ := (mem_family G).mp hn
    have off (f : G.edgeSet) (fm : f∈N) {x : V} (xf : x∈f.val) (xe : x∈e.val) : False := by
      obtain ⟨nw,more⟩ := mem_erase.mp (sub f fm x xf)
      exact (Sym2.mem_iff.mp xe).elim (mem_erase.mp more).1 nw
    refine ⟨fun em=>off e em ev ev,(mem_family G).mpr ⟨?_,?_⟩⟩
    · intro f hf x hx
      rcases mem_insert.mp hf with rfl|mem
      · exact (Sym2.mem_iff.mp hx).elim (fun h=>h ▸ hv) (fun h=>h ▸ wS)
      · exact (mem_erase.mp (mem_erase.mp (sub f mem x hx)).2).2
    · intro f hf g hg ne adj
      obtain ⟨_,x,xf,xg⟩ := lineGraph_adj_iff_exists.mp adj
      rcases mem_insert.mp hf with rfl|fm <;> rcases mem_insert.mp hg with rfl|gm
      · exact ne rfl
      · exact off g gm xg xf
      · exact off f fm xf xg
      · exact ind fm gm ne adj

theorem fixed_sum {S : Finset V} {v : V} (hv : v∈S) (w : nbrs G S v) :
    (∑M∈(family G S).filter (fun M=>edgeTo G w∈M),(X:ℝ[X])^M.card)=X*on G ((S.erase v).erase w.val) := by
  let e := edgeTo G w
  have ⟨away,add⟩ := fixed_masks G hv w
  change _=X*∑N∈family G _,X^N.card
  rw [mul_sum]
  apply sum_nbij' (fun M=>M.erase e) (insert e)
  · intro M m; exact away M (mem_filter.mp m).1 (mem_filter.mp m).2
  · intro N n; exact mem_filter.mpr ⟨(add N n).2,mem_insert_self ..⟩
  · intro M m; exact insert_erase (mem_filter.mp m).2
  · intro N n; exact erase_insert (add N n).1
  · intro M m
    have em : e∈M := (mem_filter.mp m).2
    rw [←card_erase_add_one em,pow_succ']

/-- Splitting a matching by the edge covering v gives the deletion recurrence. -/
theorem delete {S : Finset V} {v : V} (hv : v∈S) :
    on G S=on G (S.erase v)+X*∑w : nbrs G S v,on G ((S.erase v).erase w.val) := by
  let F := family G S
  have per (M : Finset G.edgeSet) (hm : M∈F) : (X:ℝ[X])^M.card=
      (if M∈family G (S.erase v) then X^M.card else 0)+
      ∑w : nbrs G S v,if edgeTo G w∈M then X^M.card else 0 := by
    rcases decompose G M hm with h|⟨w,wm,uniq⟩
    · have none (w : nbrs G S v) : edgeTo G w∉M := fun hit=>(erase_family_iff G |>.mp h).2 _ hit (Sym2.mem_mk_left ..)
      simp [h,none]
    · have no : M∉family G (S.erase v) := fun h=>(erase_family_iff G |>.mp h).2 _ wm (Sym2.mem_mk_left ..)
      rw [if_neg no,zero_add,sum_eq_single w]
      · simp [wm]
      · exact fun y _ yw=>if_neg (fun m=>yw (uniq y m))
      · simp
  change (∑M∈F,X^M.card)=_
  rw [sum_congr rfl per,sum_add_distrib,←sum_filter]
  congr 1
  · have eq : F.filter (·∈family G (S.erase v))=family G (S.erase v) := by
      ext M; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h=>((erase_family_iff G).mp h).1
    rw [eq]; rfl
  · rw [sum_comm,mul_sum]; apply sum_congr rfl; intro w _
    rw [←sum_filter]; exact fixed_sum G hv w

end
end GraphPolyNormal.Match
