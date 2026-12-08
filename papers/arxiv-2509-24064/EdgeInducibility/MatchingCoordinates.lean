import EdgeInducibility.LocalUnique
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace EdgeInducibility
open SimpleGraph
open scoped Classical
noncomputable section
variable {X : Type*} {G : SimpleGraph X} {M : G.Subgraph}

namespace MatchingCoordinates
private theorem endpoints (e : M.edgeSet) : ∃ x y : X,M.Adj x y ∧ (e : Sym2 X)=s(x,y) := by
  rcases e with ⟨⟨x,y⟩,he⟩
  exact ⟨x,y,he,rfl⟩

def first (e : M.edgeSet) := (endpoints e).choose
def second (e : M.edgeSet) := (endpoints e).choose_spec.choose

theorem ends (e : M.edgeSet) : M.Adj (first e) (second e) ∧ (e : Sym2 X)=s(first e,second e) :=
  (endpoints e).choose_spec.choose_spec

def endpoint (e : M.edgeSet) (b : Bool) : X := if b then second e else first e

def edgeOf (perf : M.IsPerfectMatching) (x : X) : M.edgeSet := perf.1.toEdge ⟨x,perf.2 x⟩

theorem edge_endpoint (perf : M.IsPerfectMatching) (e : M.edgeSet) (b : Bool) :
    edgeOf perf (endpoint e b)=e := by
  have h := (ends e).1
  cases b
  · exact (perf.1.toEdge_eq_of_adj h).trans (Subtype.ext (ends e).2.symm)
  · exact (perf.1.toEdge_eq_toEdge_of_adj h.symm).trans <|
      (perf.1.toEdge_eq_of_adj h).trans (Subtype.ext (ends e).2.symm)

theorem endpoint_injective (e : M.edgeSet) : Function.Injective (endpoint e) := by
  intro a b h
  cases a <;> cases b <;> simp_all [endpoint,(M.adj_sub (ends e).1).ne,(M.adj_sub (ends e).1).ne.symm]

/-- The two endpoints of each matching edge are precisely one signed pair.
Choosing the signs is the arbitrary labeling permitted by Definition 4.3. -/
def equivalence (perf : M.IsPerfectMatching) : M.edgeSet × Bool ≃ X :=
  Equiv.ofBijective (fun z=>endpoint z.1 z.2) ⟨by
    rintro ⟨e,i⟩ ⟨f,j⟩ eq
    have h := congrArg (edgeOf perf) eq
    change edgeOf perf (endpoint e i)=edgeOf perf (endpoint f j) at h
    rw [edge_endpoint,edge_endpoint] at h
    subst f
    exact Prod.ext rfl (endpoint_injective e eq),by
    intro x
    let e := edgeOf perf x
    have mem : x∈(e : Sym2 X) := perf.1.mem_coe_toEdge (perf.2 x)
    rw [(ends e).2,Sym2.mem_iff] at mem
    rcases mem with h|h
    · exact ⟨(e,false),h.symm⟩
    · exact ⟨(e,true),h.symm⟩⟩

theorem paired (perf : M.IsPerfectMatching) (e : M.edgeSet) :
    G.Adj (equivalence perf (e,false)) (equivalence perf (e,true)) := M.adj_sub (ends e).1

theorem matching_iff (perf : M.IsPerfectMatching) (x y : M.edgeSet × Bool) :
    M.Adj (equivalence perf x) (equivalence perf y) ↔ y=LocalGraph.mate x := by
  rcases x with ⟨e,i⟩
  have mateEdge : M.Adj (equivalence perf (e,i)) (equivalence perf (e,!i)) := by
    cases i
    · exact (ends e).1
    · exact (ends e).1.symm
  constructor
  · intro h
    exact (equivalence perf).injective (perf.1.eq_of_adj_left h mateEdge)
  · rintro rfl
    exact mateEdge

/-- The signed graph induced by a perfect matching of an arbitrary finite graph. -/
def localGraph (perf : M.IsPerfectMatching) : LocalGraph M.edgeSet :=
  LocalGraph.contract (G.comap (equivalence perf))

theorem graphRecovered (perf : M.IsPerfectMatching) : (localGraph perf).matched=G.comap (equivalence perf) :=
  LocalGraph.matched_contract _ (paired perf)

def graphIso (perf : M.IsPerfectMatching) : (localGraph perf).matched ≃g G where
  toEquiv := equivalence perf
  map_rel_iff' := by intro x y; rw [graphRecovered]; rfl

variable {Y : Type*} [Fintype X] [Fintype Y]

theorem perfect_transport {H : SimpleGraph Y} (e : G ≃g H) {w : Y→Y→ℝ} :
    FractionalPerfect H w → FractionalPerfect G (fun x y=>w (e x) (e y)) := by
  intro hw
  have total (x : X) : ∑ y,w (e x) (e y)=1 :=
    (Equiv.sum_comp e.toEquiv (w (e x))).trans (hw.2 _)
  exact ⟨⟨fun x y=>hw.1.symm _ _,fun x y=>hw.1.nonneg _ _,
    fun x y h=>hw.1.supported _ _ (mt e.map_rel_iff.mp h),fun x=>(total x).le⟩,total⟩

def matchingWeight (M : G.Subgraph) (x y : X) : ℝ := if M.Adj x y then 1 else 0

omit [Fintype X] in
theorem weight_coordinates (perf : M.IsPerfectMatching) (x y : M.edgeSet×Bool) :
    matchingWeight M (equivalence perf x) (equivalence perf y) = LocalGraph.verticalWeight x y := by
  by_cases h : y=LocalGraph.mate x
  · simp only [matchingWeight,LocalGraph.verticalWeight,if_pos h,if_pos ((matching_iff perf x y).mpr h)]
  · simp [matchingWeight,LocalGraph.verticalWeight,h,mt (matching_iff perf x y).mp h]

/-- Proposition 4.9 on an arbitrarily labeled host, using an actual
Mathlib perfect-matching subgraph and its indicator on edges. -/
theorem proposition4_9 (perf : M.IsPerfectMatching) :
    (∀ w,FractionalPerfect G w → w=matchingWeight M) ↔ (localGraph perf).Acyclic := by
  letI := Fintype.ofFinite M.edgeSet
  rw [←LocalGraph.proposition4_9]
  constructor
  · intro unique w hw
    let e := graphIso perf
    have pulled := perfect_transport e.symm hw
    have eq := unique _ pulled
    funext x y
    have atPair := congrFun (congrFun eq (e x)) (e y)
    exact (by simpa only [RelIso.symm_apply_apply] using atPair : w x y=matchingWeight M (e x) (e y)) |>.trans (weight_coordinates perf x y)
  · intro unique w hw
    let e := graphIso perf
    have eq := unique _ (perfect_transport e hw)
    funext x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    exact (congrFun (congrFun eq a) b).trans (weight_coordinates perf a b).symm

end MatchingCoordinates
end
end EdgeInducibility
