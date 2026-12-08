import EvenDegeneracy.UWHistory

namespace EvenDegeneracy.UW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] {s : ℕ}

theorem Deletes.remainder {G : SimpleGraph V} {S T : Finset V} {xs : List V}
    (h : Deletes G S xs T) : T = S \ xs.toFinset := by
  induction h with
  | nil => simp
  | cons v mem legal rest ih => rw [ih]; ext; simp; tauto

theorem Deletes.list_properties {G : SimpleGraph V} {S T : Finset V} {xs : List V}
    (h : Deletes G S xs T) : xs.Nodup ∧ ∀u∈xs,u∈S := by
  induction h with
  | nil => simp
  | cons v mem legal rest ih =>
    refine ⟨List.nodup_cons.mpr ⟨fun hv=>notMem_erase _ _ (ih.2 _ hv),ih.1⟩,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact mem
    · exact (mem_erase.mp (ih.2 _ hu)).2

omit [LinearOrder V] in
theorem helpers_sublist (tr : List (Round V)) : (helpers tr).Sublist (removed tr) := by
  induction tr with
  | nil => exact .slnil
  | cons r tr ih =>
    cases h : r.move with
    | alone => simpa [helpers,helper,removed,Round.deleted,h] using ih.cons r.pivot
    | failed => simpa [helpers,helper,removed,Round.deleted,h] using ih
    | pair w => simpa [helpers,helper,removed,Round.deleted,h] using (ih.cons r.pivot).cons_cons w

/-- In a successful prefix the deleted set splits into its principal and auxiliary vertices. -/
theorem removed_eq (tr : List (Round V)) (ok : Succeeds tr) :
    (removed tr).toFinset = (tr.map Round.pivot).toFinset ∪ (helpers tr).toFinset := by
  induction tr with
  | nil => simp [removed,helpers]
  | cons r tr ih =>
    specialize ih (fun z hz=>ok z (List.mem_cons_of_mem _ hz))
    cases h : r.move with
    | failed => exact (ok r List.mem_cons_self h).elim
    | alone | pair =>
      ext v
      simp only [Finset.ext_iff] at ih
      simp [removed,helpers,Round.deleted,helper,h] at ih ⊢
      specialize ih v
      rw [ih]

/-- All earlier rounds succeeded, and their pivots are the prefix of the prescribed order. -/
theorem prefix_pivots (G : SimpleGraph V) (B : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (ts : List V) (pre : List (Round V)) (r : Round V)
    (post : List (Round V)) (eqn : trace G B hs S q ts = pre ++ r :: post) :
    Succeeds pre ∧ pre.map Round.pivot = ts.take pre.length := by
  induction pre generalizing S q ts with
  | nil => exact ⟨by simp [Succeeds],by simp⟩
  | cons a pre ih =>
    cases ts with
    | nil => simp [trace] at eqn
    | cons u us =>
      rw [trace] at eqn
      obtain ⟨eq,e⟩ := List.cons.inj eqn
      subst a
      cases h : (round G B hs S q u).move with
      | failed => simp [h] at e
      | alone | pair =>
        rw [h] at e
        obtain ⟨ok,ord⟩ := ih _ _ us e
        refine ⟨?_,by simp [ord]⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · simp [h]
        · exact ok z hz

theorem prefix_state (G : SimpleGraph V) (B : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (ts : List V) (pre : List (Round V)) (r : Round V)
    (post : List (Round V)) (eqn : trace G B hs S q ts = pre ++ r :: post) :
    r.remaining = S \ ((ts.take pre.length).toFinset ∪ (helpers pre).toFinset) ∧
      r.used = q + (helpers pre).length ∧
      (r.move ≠ .alone → r.tested = blockAt B hs r.used ∩ r.remaining) ∧
      ∀w,r.move = .pair w → w∈blockAt B hs r.used := by
  obtain ⟨_,_,er⟩ := round_at G B hs S q ts pre r post eqn
  obtain ⟨ok,ord⟩ := prefix_pivots G B hs S q ts pre r post eqn
  have liveEq := congrArg Round.remaining er
  have usedEq := congrArg Round.used er
  simp only [round_remaining] at liveEq
  simp only [round_used] at usedEq
  refine ⟨by simpa [removed_eq _ ok,ord] using liveEq,usedEq,?_,?_⟩
  · intro h
    have odd := mt (round_alone_iff G B hs _ _ _).mpr (show
      (round G B hs (S \ (removed pre).toFinset) (q + (helpers pre).length) r.pivot).move ≠ .alone
      by rwa [←er])
    exact (congrArg Round.tested er).trans (by rw [round_tested,if_neg odd,usedEq,liveEq])
  · intro w chosen
    rw [usedEq]
    exact (round_pair_spec G B hs _ _ _ w (by rwa [←er])).2.1

end
end EvenDegeneracy.UW
