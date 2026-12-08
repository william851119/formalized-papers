import EdgeInducibility.LocalMatching

namespace EdgeInducibility.LocalGraph
open scoped Classical
variable {V : Type*} (G : LocalGraph V)

/-- Two opposite copies at each vertex lie in different layers; every directed
arc of the double cover stays in its own layer. -/
def SplitLayers : Prop := ∃ layer : V×Bool→Bool,
    (∀x,layer (mate x)=!(layer x)) ∧ ∀x y,G.Arc x y→layer x=layer y

/-- A choice of outgoing sign at each vertex makes each local edge a directed edge,
outgoing at exactly one of its endpoints. -/
def ComesFromDigraph : Prop := ∃ outSign : V→Bool,∀u v s t,0<G.mult (u,s) (v,t) →
    (s=outSign u ↔ t≠outSign v)

/-- Section 4.1. The double cover splits into two layers if and only if the
signs can be chosen to give an ordinary directed multigraph. -/
theorem double_splits_iff : G.SplitLayers ↔ G.ComesFromDigraph := by
  constructor
  · rintro ⟨layer,flip,stay⟩
    let outSign (u : V) := layer (u,true)
    have classifies (u : V) (s : Bool) : layer (u,s)=true ↔ s=outSign u := by
      have h := flip (u,true)
      change layer (u,false)=!(layer (u,true)) at h
      cases s <;> cases e : layer (u,true) <;> simp_all [outSign]
    refine ⟨outSign,?_⟩
    intro u v s t edge
    have h := stay (u,s) (v,!t) (by simpa [Arc,doubleMultiplicity] using edge)
    have f := flip (v,t)
    change layer (v,!t)=!(layer (v,t)) at f
    change _ ↔ ¬(t=outSign v)
    rw [←classifies,←not_congr (classifies v t),h,f]
    cases layer (v,t) <;> decide
  · rintro ⟨f,hf⟩
    let layer (x : V×Bool) := decide (x.2=f x.1)
    refine ⟨layer,?_,?_⟩
    · rintro ⟨v,s⟩
      cases s <;> cases h : f v <;> simp [layer,mate,h]
    · rintro ⟨u,s⟩ ⟨v,t⟩ edge
      have h := hf u v s (!t) edge
      cases s <;> cases t <;> cases a : f u <;> cases b : f v <;> simp_all [layer]

end EdgeInducibility.LocalGraph
