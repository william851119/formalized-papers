import EdgeInducibility.Fractional
import EdgeInducibility.Counts

namespace EdgeInducibility
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W X : Type*} [Fintype V] [Fintype W] [Fintype X]
variable {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
include e

theorem aut_iso : aut G=aut H := by
  let c : (G ≃g G) ≃ (H ≃g H) := {
    toFun := fun g=>(e.symm.trans g).trans e
    invFun := fun g=>(e.trans g).trans e.symm
    left_inv := fun g=>RelIso.ext (fun x=>by simp)
    right_inv := fun g=>RelIso.ext (fun x=>by simp) }
  exact Fintype.card_congr c

omit [Fintype V] [Fintype W] in
theorem copies_iso_pattern (K : SimpleGraph X) : copies G K=copies H K := by
  suffices h : copySets G K=copySets H K by rw [copies,copies,h]
  ext S
  simp only [mem_copySets]
  exact ⟨fun ⟨f⟩=>⟨e.symm.trans f⟩,fun ⟨f⟩=>⟨e.trans f⟩⟩

private theorem fractional_iso_le : fractionalNumber G≤fractionalNumber H := by
  obtain ⟨x,hx,eq⟩ := fractional_attained G
  let y (v : W) := x (e.symm v)
  have valid : FractionalIndependent H y :=
    ⟨fun v=>hx.1 _,fun v w edge=>hx.2 _ _ (e.symm.map_rel_iff.mpr edge)⟩
  have sum : ∑ v,y v=∑ u,x u := e.symm.toEquiv.sum_comp x
  exact eq ▸ sum ▸ fractional_sum_le H y valid

theorem fractionalNumber_iso : fractionalNumber G=fractionalNumber H :=
  le_antisymm (fractional_iso_le e) (fractional_iso_le e.symm)

omit [Fintype V] [Fintype W] in
theorem edgeExtremum_iso (m : ℕ) : edgeExtremum G m=edgeExtremum H m := by
  unfold edgeExtremum
  simp_rw [copies_iso_pattern e]

theorem edgeInducibility_iso : edgeInducibility G=edgeInducibility H := by
  simp only [edgeInducibility,aut_iso e,edgeExtremum_iso e,fractionalNumber_iso e]

theorem vertexInducibility_iso : vertexInducibility G=vertexInducibility H := by
  unfold vertexInducibility vertexExtremum
  simp_rw [copies_iso_pattern e,Fintype.card_congr e.toEquiv]

end
end EdgeInducibility
