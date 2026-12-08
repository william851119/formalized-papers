import EdgeInducibility.Sandwich
import EdgeInducibility.LocalUnique
import Mathlib.Data.Finset.Sort

namespace EdgeInducibility.Paw
open LocalGraph Finset Filter Real SimpleGraph
open scoped Classical Topology
noncomputable section

/-- The earlier vertex supplies its positive sign. Both signs at the later
vertex are allowed. Figure 10 is the two-vertex case of this ordered host. -/
def host (n : ℕ) : LocalGraph (Fin n) where
  mult x y := if x.1<y.1 ∧ x.2=true ∨ y.1<x.1 ∧ y.2=true then 1 else 0
  symm := by intro x y; simp only [or_comm]
  loopless := by intro v i j; simp

abbrev graph := (host 2).matched

theorem simple (n : ℕ) : (host n).SignedSimple := by
  intro a b; change (if _ then 1 else 0)≤1; split <;> decide

theorem acyclic (n : ℕ) : (host n).Acyclic := by
  let order : (host n).TopologicalOrder := {
    rank := ⟨Fin.val,Fin.val_injective⟩
    forward := fun _ => true
    signs := by
      intro u v i j h pos
      have less : u<v := h
      have rev : ¬v<u := Nat.not_lt_of_ge less.le
      cases i with
      | false => simp [host,rev] at pos
      | true => rfl }
  exact order.acyclic

private theorem local_extremum (n : ℕ) (acyc : Bool) :
    (host 2).extremum n acyc=n.choose 2 := by
  apply le_antisymm (by simpa using (host 2).extremum_le_choose n acyc)
  have all : (univ : Finset (Fin n)).powersetCard 2 ⊆ (host 2).copySets (host n) := by
    intro S h
    let e := S.orderIsoOfFin (mem_powersetCard.mp h).2
    apply LocalGraph.mem_copySets.mpr
    refine ⟨⟨e.toEquiv,fun _ => Equiv.refl _,?_⟩⟩
    intro u v i j
    change (if u<v ∧ i=true ∨ v<u ∧ j=true then 1 else 0) =
      if (e u).val<(e v).val ∧ i=true ∨ (e v).val<(e u).val ∧ j=true then 1 else 0
    have comp (x y : Fin 2) : (e x).val<(e y).val ↔ x<y := e.lt_iff_lt
    simp only [comp]
  have low := (card_le_card all).trans ((host 2).count_le_extremum acyc (host n) (fun _ => acyclic _))
  simpa [LocalGraph.copies] using low

theorem local_density (acyc : Bool) : (host 2).inducibility acyc=1 := by
  unfold LocalGraph.inducibility
  apply Tendsto.limsup_eq
  apply (tendsto_congr' (f₁:=fun _ : ℕ => (1:ℝ)) _).mp tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have nz : (n.choose 2:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  simp [local_extremum,nz]

private def adjB (x y : Fin 2 × Bool) : Bool :=
  ((x.1==y.1) && (x.2!=y.2)) || ((decide (x.1<y.1) && x.2) || (decide (y.1<x.1) && y.2))

private theorem adj_iff (x y : Fin 2 × Bool) : graph.Adj x y ↔ adjB x y=true := by
  rcases x with ⟨a,i⟩; rcases y with ⟨b,j⟩
  simp [graph,matched,host,adjB]
  split <;> tauto

private def perm (b : Bool) (x : Fin 2 × Bool) := (x.1,if x.1=0 then x.2 else b ^^ x.2)

set_option maxHeartbeats 800000 in
private theorem rigid : ∀f : (Fin 2×Bool)→Fin 2×Bool, (∀x y,f x=f y → x=y) →
    (∀x y,adjB (f x) (f y)=adjB x y) → ∀x, f x=perm (f (1,false)).2 x := by
  decide +kernel

theorem aut_graph : aut graph=2 := by
  let action (b : Bool) : graph ≃g graph := {
    toEquiv := {
      toFun := perm b
      invFun := perm b
      left_inv := fun x => (show ∀b x,perm b (perm b x)=x by decide) b x
      right_inv := fun x => (show ∀b x,perm b (perm b x)=x by decide) b x }
    map_rel_iff' := by
      intro x y
      rw [adj_iff,adj_iff]
      change adjB (perm b x) (perm b y)=true ↔ adjB x y=true
      rw [(show ∀ b x y,adjB (perm b x) (perm b y)=adjB x y by decide) b x y] }
  let e : (graph ≃g graph) ≃ Bool := {
    toFun := fun f => (f (1,false)).2
    invFun := action
    left_inv := fun f => RelIso.ext (fun x => (rigid f (fun _ _ e => f.injective e)
      (fun u v => Bool.eq_iff_iff.mpr ((adj_iff ..).symm.trans (f.map_rel_iff.trans (adj_iff ..)))) x).symm)
    right_inv := fun b => by cases b <;> rfl }
  simpa only [aut,Fintype.card_bool] using Fintype.card_congr e

/-- The paw has a unique fractional perfect matching. Its local pattern has
density one in the ordered hosts, giving its edge inducibility by Theorem 4.12. -/
theorem density : edgeInducibility graph=1/4 := by
  have h := (host 2).theorem4_12 (simple 2) ((host 2).proposition4_9.mpr (acyclic 2))
  rw [local_density,local_density,aut_graph] at h
  norm_num [Nat.factorial] at h
  change edgeInducibility (host 2).matched=1/4
  linarith [h.1,h.2]

end
end EdgeInducibility.Paw
