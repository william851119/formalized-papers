import GraphPolyNormal.GraphMatrices
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace GraphPolyNormal.Graphs
open Finset Matrix SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev bipComponents := {c : G.ConnectedComponent // c.toSimpleGraph.IsBipartite}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem abs_on_component {f : V→ℝ} (alt : ∀x y,G.Adj x y→f x= -f y)
    {x y : V} (h : G.Reachable x y) : |f x|=|f y| := by
  obtain ⟨w⟩ := h
  induction w with
  | nil=>rfl
  | cons edge _ ih=>exact (by rw [alt _ _ edge,abs_neg] : |_|=|_|).trans ih

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A nonvanishing alternating function on a connected component provides
a two-coloring, by the sign of its value. -/
private theorem color_of_active {f : V→ℝ} (alt : ∀x y,G.Adj x y→f x= -f y)
    {v : V} (nz : f v≠0) : (G.connectedComponentMk v).toSimpleGraph.IsBipartite := by
  let c := G.connectedComponentMk v
  refine ⟨SimpleGraph.Coloring.mk (fun a : c=>if 0<f a.val then (0:Fin 2) else 1) ?_⟩
  intro a b e
  have eq := alt a b e
  have ab : G.Reachable a.val v := ConnectedComponent.exact a.prop
  have nza : f a.val≠0 := by
    intro za
    have same := abs_on_component G alt ab
    rw [za,abs_zero] at same
    exact nz (abs_eq_zero.mp same.symm)
  by_cases pa : 0<f a.val
  · have pb : ¬0<f b.val := by linarith
    simp [pa,pb]
  · have pb : 0<f b.val := by rcases lt_or_gt_of_ne nza with h|h <;> linarith
    simp [pa,pb]

/-- The sign function of a chosen bipartition, normalized to 1 at its
component representative and extended by zero to the rest of the graph. -/
private def unitSign (c : bipComponents G) (v : V) : ℝ :=
  if h : v∈c.val.supp then
    if c.prop.some ⟨v,h⟩=c.prop.some ⟨c.val.out,c.val.out_eq⟩ then 1 else -1
  else 0

private theorem unitSign_edge (c : bipComponents G) {a b : V} (e : G.Adj a b) :
    unitSign G c a= -unitSign G c b := by
  have cc := ConnectedComponent.connectedComponentMk_eq_of_adj e
  by_cases ha : a∈c.val.supp
  · have hb : b∈c.val.supp := cc.symm.trans ha
    let col := c.prop.some
    let u : Fin 2 := col ⟨a,ha⟩
    let v : Fin 2 := col ⟨b,hb⟩
    let r : Fin 2 := col ⟨c.val.out,c.val.out_eq⟩
    have uv : u≠v := col.valid (show c.val.toSimpleGraph.Adj ⟨a,ha⟩ ⟨b,hb⟩ from e)
    simp only [unitSign,dif_pos ha,dif_pos hb]
    change (if u=r then (1:ℝ) else -1)= -(if v=r then 1 else -1)
    have diff : (u=r) ↔ v≠r := by
      simpa only [ne_eq,Fin.ext_iff] using (show u.val=r.val ↔ v.val≠r.val by
        have hv : u.val≠v.val := fun eq=>uv (Fin.ext eq)
        omega)
    by_cases h : v=r <;> simp [diff,h]
  · have hb : b∉c.val.supp := fun m=>ha (cc.trans m)
    simp [unitSign,ha,hb]

private theorem unitSign_rep (c d : bipComponents G) : unitSign G c d.val.out=if d=c then 1 else 0 := by
  by_cases e : d=c
  · subst d
    have h : c.val.out∈c.val.supp := c.val.out_eq
    rw [unitSign,dif_pos h]
    simp
  · have off : d.val.out∉c.val.supp := fun m=>e (Subtype.ext (d.val.out_eq.symm.trans m))
    simp [unitSign,off,e]

theorem signless_nullity :
    Module.finrank ℝ (signless G ℝ).mulVecLin.ker=Nat.card (bipComponents G) := by
  classical
  let K := (signless G ℝ).mulVecLin.ker
  let F : K→ₗ[ℝ](bipComponents G→ℝ) :=
    { toFun := fun f c=>f.val c.val.out
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f zero
    have alt := (signless_ker_iff G f.val).mp f.prop
    apply Subtype.ext; funext v
    change f.val v=0
    by_contra active
    let c : bipComponents G := ⟨G.connectedComponentMk v,color_of_active G alt active⟩
    have z : f.val c.val.out=0 := congrFun zero c
    have reach : G.Reachable c.val.out v := ConnectedComponent.exact c.val.out_eq
    have eq := abs_on_component G alt reach
    rw [z,abs_zero] at eq
    exact active (abs_eq_zero.mp eq.symm)
  have sur : Function.Surjective F := by
    intro coeff
    let f (v : V) := ∑c : bipComponents G,unitSign G c v*coeff c
    have belongs : f∈K := by
      apply (signless_ker_iff G f).mpr
      intro a b e
      simp only [f,unitSign_edge G _ e,neg_mul,Finset.sum_neg_distrib]
    refine ⟨⟨f,belongs⟩,?_⟩
    funext d
    change ∑c : bipComponents G,unitSign G c d.val.out*coeff c=coeff d
    simp [unitSign_rep,ite_mul]
  have e := LinearEquiv.ofBijective F ⟨inj,sur⟩
  exact e.finrank_eq.trans (by simp [Nat.card_eq_fintype_card])

theorem signless_zero : (signless G ℝ).charpoly.rootMultiplicity 0=Nat.card (bipComponents G) :=
  (spectral_nullity _ (signless_pos G).isHermitian).trans (signless_nullity G)

end
end GraphPolyNormal.Graphs
