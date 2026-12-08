import EvenDegeneracy.UWProcess

namespace EvenDegeneracy.UW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] {s : ℕ}

def helper (r : Round V) : Option V :=
  match r.move with
  | .pair w => some w
  | _ => none

def helpers (tr : List (Round V)) : List V := tr.filterMap helper

private theorem trace_cons (G : SimpleGraph V) (B : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (u : V) (us : List V) :
    trace G B hs S q (u::us) = round G B hs S q u ::
      (match (round G B hs S q u).move with
      | .alone => trace G B hs (S.erase u) q us
      | .pair w => trace G B hs ((S.erase w).erase u) (q+1) us
      | .failed => []) := rfl

private theorem erase_sdiff (S T : Finset V) (x : V) :
    S.erase x \ T = S \ insert x T := by ext; simp; tauto

theorem Deletes.subset {G : SimpleGraph V} {S T : Finset V} {xs : List V}
    (h : Deletes G S xs T) : T ⊆ S := by
  induction h with
  | nil => exact fun _ h=>h
  | cons _ _ _ _ ih => exact ih.trans (erase_subset _ _)

/-- A transcript prefix determines the two pointers, the remaining vertices and the next pivot.
This includes the last query of a failed run. -/
theorem round_at (G : SimpleGraph V) (B : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (targets : List V) (pre : List (Round V)) (r : Round V)
    (post : List (Round V)) (eqn : trace G B hs S q targets = pre ++ r :: post) :
    ∃ us, targets.drop pre.length = r.pivot::us ∧
      r = round G B hs (S \ (removed pre).toFinset) (q + (helpers pre).length) r.pivot := by
  induction pre generalizing S q targets with
  | nil =>
    cases targets with
    | nil => simp [trace] at eqn
    | cons u us =>
      rw [trace_cons] at eqn
      have h := (List.cons.inj eqn).1
      subst r
      exact ⟨us,by simp,by simp [removed,helpers]⟩
  | cons a pre ih =>
    cases targets with
    | nil => simp [trace] at eqn
    | cons u us =>
      rw [trace_cons] at eqn
      obtain ⟨ra,e⟩ := List.cons.inj eqn
      subst a
      cases step : (round G B hs S q u).move with
      | failed => simp [step] at e
      | alone =>
        rw [step] at e
        obtain ⟨vs,tail,roundEq⟩ := ih (S.erase u) q us e
        refine ⟨vs,tail,?_⟩
        simpa [removed,List.flatMap_cons,Round.deleted,helpers,helper,step,erase_sdiff] using roundEq
      | pair w =>
        rw [step] at e
        obtain ⟨vs,tail,roundEq⟩ := ih ((S.erase w).erase u) (q+1) us e
        refine ⟨vs,tail,?_⟩
        simpa [removed,List.flatMap_cons,Round.deleted,helpers,helper,step,erase_sdiff,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using roundEq

/-- The output lists every deletion in its legal order, including the helper before an odd pivot. -/
theorem trace_correct (G : SimpleGraph V) (B : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (targets : List V) (nd : targets.Nodup)
    (active : ∀u∈targets,u∈S) (parts : ∀u∈targets, ∀ j, u ∉ B j)
    (ok : Succeeds (trace G B hs S q targets)) :
    ∃ T, Deletes G S (removed (trace G B hs S q targets)) T ∧
      (∀v∈targets,v∉T) := by
  induction targets generalizing S q with
  | nil => exact ⟨S,.nil _,by simp⟩
  | cons u us ih =>
    have hu := active u (by simp)
    obtain ⟨fresh,tailnd⟩ := List.nodup_cons.mp nd
    have tailparts : ∀v∈us,∀j,v∉B j := fun v hv => parts v (by simp [hv])
    rw [trace_cons] at ok ⊢
    cases h : (round G B hs S q u).move with
    | failed => exact (ok _ (List.mem_cons_self) h).elim
    | alone =>
      simp only [h] at ok
      have tailactive : ∀v∈us,v∈S.erase u := fun v hv =>
        mem_erase.mpr ⟨fun e=>fresh (e ▸ hv),active v (by simp [hv])⟩
      obtain ⟨T,legal,absent⟩ := ih (S.erase u) q tailnd tailactive tailparts
        (fun r hr=>ok r (List.mem_cons_of_mem _ hr))
      have sub := Deletes.subset legal
      refine ⟨T,?_,?_⟩
      · simpa [removed,Round.deleted,h] using
          (Deletes.cons u hu ((round_alone_iff G B hs S q u).mp h) legal)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact fun x=>notMem_erase _ _ (sub x)
        · exact absent v hv
    | pair w =>
      simp only [h] at ok
      obtain ⟨odd,block,hw,adj,even,_⟩ := round_pair_spec G B hs S q u w h
      have tailactive : ∀v∈us,v∈(S.erase w).erase u := by
        intro v hv
        exact mem_erase.mpr ⟨fun e=>fresh (e ▸ hv),mem_erase.mpr
          ⟨fun e=>tailparts v hv _ (e.symm ▸ block),active v (by simp [hv])⟩⟩
      obtain ⟨T,legal,absent⟩ := ih ((S.erase w).erase u) (q+1) tailnd tailactive tailparts
        (fun r hr=>ok r (List.mem_cons_of_mem _ hr))
      have sub := Deletes.subset legal
      have evenAfter : Even (neighborCount G (S.erase w) u) := by
        have toggle := neighborCount_erase_adj G S hw adj
        rw [Nat.even_iff] at odd ⊢
        omega
      refine ⟨T,?_,?_⟩
      · simpa [removed,Round.deleted,h] using (Deletes.cons w hw even (Deletes.cons u
          (mem_erase.mpr ⟨adj.ne,hu⟩) evenAfter legal))
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact fun x=>notMem_erase _ _ (sub x)
        · exact absent v hv

end
end EvenDegeneracy.UW
