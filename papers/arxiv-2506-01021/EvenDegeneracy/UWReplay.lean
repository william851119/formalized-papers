import EvenDegeneracy.UWFrozen
import EvenDegeneracy.UWAnswers

namespace EvenDegeneracy.UW.Prefix
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (F : Prefix V s)

private def picked (r : Round V) := (helper r).getD r.pivot

omit [Fintype V] [LinearOrder V] in
private theorem picked_list (tr : List (Round V)) :
    (tr.filter (fun r=>(helper r).isSome)).map picked=helpers tr := by
  induction tr with
  | nil => rfl
  | cons r tr ih => cases h : r.move <;> simp [picked,helper,h,helpers] at ih ⊢ <;> exact ih

private theorem picked_unique {a b : Round V} {w : V} (ha : a∈F.tr) (hb : b∈F.tr)
    (ma : a.move=.pair w) (mb : b.move=.pair w) : a=b := by
  have nd : ((F.tr.filter (fun z=>(helper z).isSome)).map picked).Nodup :=
    (picked_list F.tr).symm ▸ F.order_nodup
  exact List.inj_on_of_nodup_map nd (List.mem_filter.mpr ⟨ha,by simp [helper,ma]⟩)
    (List.mem_filter.mpr ⟨hb,by simp [helper,mb]⟩) (by simp [picked,helper,ma,mb])

theorem visited_of_pair (r : Round V) (hr : r∈F.tr) {w : V} (mv : r.move=.pair w) :
    ∃j : Fin F.order.length,F.visitedRound j=r ∧ F.order.get j=w := by
  have mem : w∈F.order := List.mem_filterMap.mpr ⟨r,hr,by simp [helper,mv]⟩
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp mem
  obtain ⟨pre,post,split,h,_⟩ := F.visited_spec i
  exact ⟨i,F.picked_unique (by rw [split]; simp) hr (eq ▸ h) mv,eq⟩

/-- Every auxiliary star actually queried in the prefix is the full row at its visit key. -/
theorem queried_helper (extra : Bool) (r : Round V) (hr : r∈F.tr) {w : V} (hw : w∈r.tested) :
    ∃k : (F.grid extra).Key,(F.grid extra).center k=w ∧ F.liveRow ((F.grid extra).start k)=r.remaining := by
  obtain ⟨pre,post,split⟩ := List.append_of_mem hr
  obtain ⟨_,_,roundEq⟩ := round_at F.G F.B F.hs univ 0 F.targets pre r post split
  cases mv : r.move with
  | failed => exact (F.success _ hr mv).elim
  | alone =>
    have hm := congrArg Round.move roundEq
    have ev := (round_alone_iff F.G F.B F.hs _ _ _).mp (hm.symm.trans mv)
    have e := congrArg Round.tested roundEq
    rw [round_tested,if_pos ev] at e
    exact (notMem_empty _ (e ▸ hw)).elim
  | pair x =>
    obtain ⟨j,eq,_⟩ := F.visited_of_pair r hr mv
    let t : Fin (F.order.length+extra.toNat) := ⟨j.val,by have := j.isLt; omega⟩
    have mem : w∈F.candidateBlock t.val := (F.visited_candidates j) ▸ (eq.symm ▸ hw)
    let k : (F.grid extra).Key := ⟨(t,w),(F.candidate_index extra t w).mp mem⟩
    exact ⟨k,rfl,by change F.liveRow j.val=_; simp [liveRow,j.isLt,eq]⟩

private theorem earlier_disjoint (pre : List (Round V)) (r : Round V) (post : List (Round V))
    (split : F.tr=pre++r::post) : Disjoint (removed pre).toFinset F.left := by
  apply disjoint_left.mpr
  intro v hv h
  apply (mem_sdiff.mp h).2
  simp only [split,removed,List.flatMap_append,List.toFinset_append,mem_union]
  exact Or.inl hv

theorem tested_off (r : Round V) (hr : r∈F.tr) : Disjoint r.tested F.reserve := by
  apply disjoint_left.mpr
  intro w hw hres
  obtain ⟨k,eq,_⟩ := F.queried_helper false r hr hw
  exact (F.grid false).center_not_reserve k (eq.symm ▸ hres)

private theorem pivot_mem (r : Round V) (hr : r∈F.tr) : r.pivot∈F.targets :=
  F.all_pivots ▸ List.mem_map.mpr ⟨r,hr,rfl⟩

theorem pivot_gone (r : Round V) (hr : r∈F.tr) : r.pivot∉F.left := by
  intro h
  apply (mem_sdiff.mp h).2
  rw [removed_eq F.tr F.success,F.all_pivots]
  exact mem_union_left _ (List.mem_toFinset.mpr (F.pivot_mem r hr))

/-- The refined history Γ fixes the original adaptive decisions. Extra unqueried
rows can be included in P when taking the joint parity estimate. -/
theorem replay (extra : Bool) (A P : Finset V) (covers : ∀u∈F.targets,u∈P)
    (H : SimpleGraph V) (agree : ∀e∈(F.grid extra).sigma₁ F.left,encode F.G e=encode H e)
    (par : ∀i,edgeParity F.G (F.fullRows extra A P i)=edgeParity H (F.fullRows extra A P i)) :
    trace H F.B F.hs univ 0 F.targets=F.tr := by
  symm
  apply trace_eq_of_agrees
  intro r hr
  have hu := F.pivot_mem r hr
  let u : P := ⟨r.pivot,covers _ hu⟩
  have pivot := par (some (Sum.inl u))
  change edgeParity F.G (star r.pivot (F.principalLive A r.pivot))=
    edgeParity H (star r.pivot (F.principalLive A r.pivot)) at pivot
  have query : edgeParity F.G (star r.pivot r.remaining)=edgeParity H (star r.pivot r.remaining) := by
    by_cases ha : r.pivot∈A
    · simp [principalLive,ha] at pivot
      obtain ⟨pre,post,split⟩ := List.append_of_mem hr
      obtain ⟨_,_,eq⟩ := round_at F.G F.B F.hs univ 0 F.targets pre r post split
      have state := congrArg Round.remaining eq
      simp only [round_remaining] at state
      rw [state]
      have gone := F.earlier_disjoint pre r post split
      exact (F.grid extra).observation4_6 _ _ (F.outside _ hu) gone
        (gone.mono_right F.reserve_left) F.G H pivot agree
    · rwa [F.queried_principal A r hr ha] at pivot
  have evenEq (v : V) (h : edgeParity F.G (star v r.remaining)=edgeParity H (star v r.remaining)) :
      Even (neighborCount F.G r.remaining v) ↔ Even (neighborCount H r.remaining v) := by
    simp only [edgeParity_star] at h
    rw [even_iff_two_dvd,even_iff_two_dvd,←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff,h]
  refine ⟨evenEq _ query,?_⟩
  intro w hw
  obtain ⟨k,center,live⟩ := F.queried_helper extra r hr hw
  have parW := par (some (Sum.inr k))
  change edgeParity F.G (star _ (F.liveRow _))=edgeParity H (star _ (F.liveRow _)) at parW
  rw [center,live] at parW
  refine ⟨?_,evenEq _ parW⟩
  by_cases eq : r.pivot=w
  · rw [eq]; simp
  · let e := pair r.pivot w eq
    have he := (F.grid extra).observation4_7 F.left r.tested (F.outside _ hu) (F.pivot_gone r hr)
      (F.tested_off r hr) F.G H agree e ((mem_star ..).mpr ⟨w,hw,rfl⟩)
    simpa [encode,pair,e] using (show encode F.G e=1 ↔ encode H e=1 by rw [he])

end
end EvenDegeneracy.UW.Prefix
