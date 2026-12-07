import ConvexHoles.ConeRules
import ConvexHoles.SignatureWedgeBounds

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Turning the vertex-cone sign obstruction into a mixed five-hole
retains all left and right points of the given configuration. -/
theorem mixed_hole_of_cone_refutation {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (nonempty : B.Nonempty) (convex : ConvexPosition A) (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,L a<L b) {c : Space 2} (ca : c∈A) (all : AllInVertexCone A B c)
    (refute : ConeCounterexample A.card B.card → False) : (dividedHoles A B).Nonempty := by
  let R := chooseDividedLabels A B ⟨c,ca⟩ nonempty L sep
  by_contra no
  let S : SignatureObstruction A.card B.card := ⟨R.sign,R.packet,by
    rw [R.extend gp]
    rintro ⟨w,cross,cycle⟩
    exact no (R.cycle gp cross cycle)⟩
  apply refute
  refine ⟨S,?_,?_⟩
  · change ¬LeftTriangleWitness (l:=A.card) (r:=B.card) (extendSigns R.sign)
    rw [R.extend gp]
    exact R.convex_no_left_triangle convex
  · obtain ⟨u,ua,v,va,cu,cv,uv,inside⟩ := all
    let ix (p : Space 2) (pa : p∈A) := R.labels.symm ⟨p,Finset.mem_union_left B pa⟩
    have value (p) (pa : p∈A) : (R.labels (ix p pa)).val=p := congrArg Subtype.val (R.labels.apply_symm_apply _)
    have left (p) (pa : p∈A) : (ix p pa).val<A.card := (R.left _).mp ((value p pa).symm ▸ pa)
    have neq {p q} (pa : p∈A) (qa : q∈A) (pq : p≠q) : ix p pa≠ix q qa := fun eq =>
      pq ((value p pa).symm.trans ((congrArg (fun z=>(R.labels z).val) eq).trans (value q qa)))
    obtain ⟨a,b,order,sign,region⟩ := R.sector gp (ix c ca) (ix u ua) (ix v va)
      (neq ca ua cu) (neq ca va cv) (neq ua va uv)
    refine ⟨ix c ca,a,b,?_⟩
    change (ix c ca).val<A.card ∧ a.val<A.card ∧ b.val<A.card ∧ extendSigns R.sign (ix c ca) a b=true ∧ _
    rw [R.extend gp]
    have vertices : a.val<A.card ∧ b.val<A.card := by
      rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      exacts [⟨left u ua,left v va⟩,⟨left v va,left u ua⟩]
    refine ⟨left c ca,vertices.1,vertices.2,sign,?_⟩
    intro p pc pa pb
    have original : (R.labels p).val∈planarWedge (R.labels (ix c ca)).val
        (R.labels (ix u ua)).val (R.labels (ix v va)).val := by
      simpa only [value] using inside (R.labels p).val (R.labels p).property
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (region p pc pa pb).mp original
    · exact (region p pc pb pa).mp original

end
end ConvexHoles
