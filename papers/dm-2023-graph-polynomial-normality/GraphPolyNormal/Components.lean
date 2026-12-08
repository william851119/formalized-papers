import GraphPolyNormal.GraphCounts
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace GraphPolyNormal.Indep
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- No edge leads from T to a vertex of S outside T. -/
def ClosedIn (T S : Finset V) := ∀x∈T,∀y∈S,G.Adj x y→y∈T

def ConnectedSet (H : Finset V) := H.Nonempty ∧
  ∀T⊆H,T.Nonempty → ClosedIn G T H → H⊆T

def Component (H S : Finset V) := H⊆S ∧ ConnectedSet G H ∧ ClosedIn G H S

theorem component_unique {S H K : Finset V} (h : Component G H S) (k : Component G K S)
    {u : V} (hu : u∈H) (ku : u∈K) : H=K := by
  have part {L M : Finset V} (l : Component G L S) (m : Component G M S) (lu : u∈L) (mu : u∈M) : L⊆M := by
    refine (show L⊆L∩M from ?_).trans inter_subset_right
    apply l.2.1.2 (L∩M) inter_subset_left ⟨u,mem_inter.mpr ⟨lu,mu⟩⟩
    intro x hx y hy xy
    exact mem_inter.mpr ⟨hy,m.2.2 x (mem_inter.mp hx).2 y (l.1 hy) xy⟩
  exact Subset.antisymm (part h k hu ku) (part k h ku hu)

theorem component_exists (S : Finset V) {u : V} (hu : u∈S) :
    ∃H,Component G H S ∧ u∈H := by
  let H := S.filter (fun v=>∀T : Finset V,u∈T→ClosedIn G T S→v∈T)
  have mem : u∈H := mem_filter.mpr ⟨hu,fun _ m _=>m⟩
  have sub : H⊆S := filter_subset ..
  have close : ClosedIn G H S := by
    intro x hx y hy xy
    refine mem_filter.mpr ⟨hy,fun T ut cl=>cl x ((mem_filter.mp hx).2 T ut cl) y hy xy⟩
  have min (T : Finset V) (ut : u∈T) (cl : ClosedIn G T S) : H⊆T :=
    fun _ hx=>(mem_filter.mp hx).2 T ut cl
  refine ⟨H,⟨sub,⟨⟨u,mem⟩,?_⟩,close⟩,mem⟩
  intro T th nonempty closed
  by_cases ut : u∈T
  · exact min T ut (fun x hx y hy xy=>closed x hx y (close x (th hx) y hy xy) xy)
  have exclude : H⊆H\T := by
    apply min _ (mem_sdiff.mpr ⟨mem,ut⟩)
    intro x hx y hy xy
    obtain ⟨xh,xt⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨close x xh y hy xy,fun yt=>xt (closed y yt x xh xy.symm)⟩
  obtain ⟨v,vt⟩ := nonempty
  exact False.elim ((mem_sdiff.mp (exclude (th vt))).2 vt)

theorem induced_connected {H : Finset V} (h : ConnectedSet G H) : (G.induce (H:Set V)).Connected := by
  letI : Nonempty ↥(H:Set V) := Set.nonempty_coe_sort.mpr h.1
  constructor
  intro u v
  let K := H.filter (fun w=>∃hw : w∈H,(G.induce (H:Set V)).Reachable u ⟨w,hw⟩)
  have uk : u.val∈K := mem_filter.mpr ⟨u.prop,u.prop,Reachable.refl _⟩
  have full : H⊆K := by
    apply h.2 K (filter_subset ..) ⟨_,uk⟩
    intro x hx y hy xy
    obtain ⟨xh,walk⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨hy,hy,walk.trans ((show (G.induce (H:Set V)).Adj ⟨x,xh⟩ ⟨y,hy⟩ from xy).reachable)⟩
  exact (mem_filter.mp (full v.prop)).2.choose_spec

omit [DecidableEq V] in
theorem singleton_connected (x : V) : ConnectedSet G {x} := by
  refine ⟨singleton_nonempty _,fun T sub nonempty _=>?_⟩
  obtain ⟨w,hw⟩ := nonempty
  have wx := mem_singleton.mp (sub hw)
  exact singleton_subset_iff.mpr (wx ▸ hw)

end
end GraphPolyNormal.Indep
