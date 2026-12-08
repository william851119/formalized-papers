import EvenDegeneracy.TwoRemovals
import EvenDegeneracy.RemovalInputs

namespace EvenDegeneracy.UW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ}

omit [Fintype V] in
theorem Deletes.remaining {G : SimpleGraph V} {S T : Finset V} {xs : List V} (h : Deletes G S xs T) :
    T=S\xs.toFinset := by
  induction h with
  | nil => simp
  | cons v _ _ _ ih => rw [ih]; ext; simp; tauto

namespace SideRun
variable (D : SideRun V s)

omit [Fintype V] in
theorem kept_iff (v : D.W) : v∈D.side.kept ↔ v.val∉D.order := by
  rw [Stars.Side.kept,Stars.Side.mem_remaining,List.mem_iff_get]
  constructor
  · rintro all ⟨i,eq⟩
    exact all i i.isLt (Subtype.ext eq)
  · rintro no i _ eq
    exact no ⟨i,congrArg Subtype.val eq⟩

omit [Fintype V] in
theorem kept_card : D.side.kept.card = D.W.card-D.order.length := by
  have eq : D.side.kept = univ \ univ.map D.side.removed := by
    ext v
    simp only [Stars.Side.kept,Stars.Side.mem_remaining,mem_sdiff,mem_univ,true_and,mem_map,not_exists]
    exact ⟨fun h i => h i i.isLt,fun h i _ => h i⟩
  rw [eq,card_sdiff_of_subset (subset_univ _),card_map,card_univ,card_univ,Fintype.card_fin,Fintype.card_coe]

/-- On a successful paired observation, the surviving side really is the
vertex set at the end of the legal deletion list, also for every other graph
that produced the same observation. -/
theorem finish (start : D.started=univ) (cover : ∀v,v∉D.W → v∈D.targets) (H : SimpleGraph V)
    (same : trace H D.B D.hs D.started 0 D.targets=D.transcript)
    (good : EvenDegenerate ((H.induce (D.W : Set V)).induce (D.side.kept : Set D.W))) : EvenDegenerate H := by
  have ok : Succeeds (trace H D.B D.hs D.started 0 D.targets) := same ▸ D.ok
  obtain ⟨T,legal,absent⟩ := trace_correct H D.B D.hs D.started 0 D.targets D.nd D.active
    (fun v hv j inside => D.outside v hv (D.contained j inside)) ok
  have pivot {r : Round V} (h : r∈D.transcript) : r.pivot∈D.targets := by
    obtain ⟨pre,post,split⟩ := List.append_of_mem h
    obtain ⟨tail,eq,_⟩ := round_at D.G D.B D.hs D.started 0 D.targets pre r post split
    exact List.mem_of_mem_drop (eq ▸ List.mem_cons_self)
  have left := legal.remaining
  rw [same,start,removed_eq D.transcript D.ok] at left
  have set : T=D.side.kept.map (Function.Embedding.subtype _) := by
    ext v
    constructor
    · intro hv
      have mem : v∈D.W := by by_contra off; exact absent v (cover v off) hv
      have neg := (mem_sdiff.mp (left ▸ hv)).2
      exact mem_map.mpr ⟨⟨v,mem⟩,(D.kept_iff _).mpr (fun h => neg (mem_union_right _ (List.mem_toFinset.mpr h))),rfl⟩
    · intro hv
      obtain ⟨w,keep,rfl⟩ := mem_map.mp hv
      rw [left]
      refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
      rcases mem_union.mp h with p|r
      · obtain ⟨q,hq,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp p)
        exact D.outside _ (pivot hq) (eq.symm ▸ w.property)
      · exact (D.kept_iff w).mp keep (List.mem_toFinset.mp r)
  obtain ⟨U,small,tail⟩ := good
  have tail' := lift_induced (H.induce (D.W : Set V)) D.side.kept tail
  have full : (univ : Finset D.side.kept).map (Function.Embedding.subtype _) = D.side.kept := by
    ext v
    exact ⟨fun hv => by obtain ⟨w,_,rfl⟩ := mem_map.mp hv; exact w.property,
      fun hv => mem_map.mpr ⟨⟨v,hv⟩,mem_univ _,rfl⟩⟩
  have tail'' : Eliminates (H.induce (D.W : Set V)) D.side.kept (U.map (Function.Embedding.subtype _)) := by
    convert tail' using 1
    · exact full.symm
    · rfl
  have chain := lift_induced H D.W tail''
  have first := legal.eliminates
  rw [start,set] at first
  exact ⟨_,by simpa using small,first.trans chain⟩

end SideRun
end
end EvenDegeneracy.UW
