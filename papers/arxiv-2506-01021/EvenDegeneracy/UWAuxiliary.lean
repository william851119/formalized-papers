import EvenDegeneracy.UWPrefixes

namespace EvenDegeneracy.UW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] {s : ℕ}

omit [LinearOrder V] in
theorem split_helper (tr : List (Round V)) (j : ℕ) (hj : j < (helpers tr).length) :
    ∃ pre r post, tr=pre ++ r::post ∧ r.move=.pair ((helpers tr)[j]) ∧
      (helpers pre).length=j := by
  induction tr generalizing j with
  | nil => simp [helpers] at hj
  | cons r tr ih =>
    cases h : r.move with
    | failed | alone =>
      have eq : helpers (r::tr)=helpers tr := by simp [helpers,helper,h]
      obtain ⟨pre,z,post,split,pair,hlen⟩ := ih j (by simpa [eq] using hj)
      refine ⟨r::pre,z,post,by simp [split],by simpa [eq] using pair,?_⟩
      simpa [helpers,helper,h] using hlen
    | pair w =>
      have eq : helpers (r::tr)=w::helpers tr := by simp [helpers,helper,h]
      cases j with
      | zero => exact ⟨[],r,tr,rfl,by simpa [eq] using h,rfl⟩
      | succ j =>
        obtain ⟨pre,z,post,split,pair,hlen⟩ := ih j (by simpa [eq] using hj)
        refine ⟨r::pre,z,post,by simp [split],by simpa [eq] using pair,?_⟩
        simpa [helpers,helper,h] using congrArg Nat.succ hlen

theorem auxiliary_block (G : SimpleGraph V) (B : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (ts : List V) (tr : List (Round V))
    (ht : trace G B hs S q ts=tr) (j : Fin (helpers tr).length) :
    (helpers tr).get j ∈ blockAt B hs (q+j.val) := by
  obtain ⟨pre,r,post,split,pair,hlen⟩ := split_helper tr j.val j.isLt
  obtain ⟨_,used,_,chosen⟩ := prefix_state G B hs S q ts pre r post (ht.trans split)
  simpa [used,hlen] using chosen _ pair

/-- The injectively indexed auxiliary removals in Remark 4.2. -/
def auxiliaryOrder {tr : List (Round V)} (nd : (helpers tr).Nodup) :
    Fin (helpers tr).length ↪ V :=
  ⟨(helpers tr).get, (List.nodup_iff_injective_get.mp nd)⟩

theorem helpers_nodup (G : SimpleGraph V) (B : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (ts : List V) (nd : ts.Nodup) (active : ∀u∈ts,u∈S)
    (parts : ∀u∈ts, ∀j, u∉B j) (ok : Succeeds (trace G B hs S q ts)) :
    (helpers (trace G B hs S q ts)).Nodup := by
  obtain ⟨_,legal,_⟩ := trace_correct G B hs S q ts nd active parts ok
  exact (Deletes.list_properties legal).1.sublist (helpers_sublist _)

end
end EvenDegeneracy.UW
