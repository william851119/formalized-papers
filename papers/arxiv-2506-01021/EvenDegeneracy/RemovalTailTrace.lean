import EvenDegeneracy.SectionFiveSizes
import EvenDegeneracy.Random.Stars
import EvenDegeneracy.PrefixTail
import Mathlib.Data.List.FinRange

namespace EvenDegeneracy.UW
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] {s : ℕ}

/-- Extending a successful input by one target appends its round to the transcript. -/
theorem trace_snoc (G : SimpleGraph V) (B : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (ts : List V) (u : V) :
    let old := trace G B hs S q ts
    trace G B hs S q (ts++[u]) = if Succeeds old then
      old++[round G B hs (S\(removed old).toFinset) (q+(helpers old).length) u] else old := by
  have erase (S T : Finset V) (v : V) : S.erase v\T=S\insert v T := by ext; simp; tauto
  have sc (r : Round V) (rs : List (Round V)) : Succeeds (r::rs) ↔ r.move≠.failed ∧ Succeeds rs := by simp [Succeeds]
  dsimp only
  induction ts generalizing S q with
  | nil =>
    simp only [List.nil_append,trace,List.nil_append,removed,helpers,List.flatMap_nil,List.filterMap_nil,
      List.toFinset_nil,sdiff_empty,List.length_nil,Nat.add_zero]
    cases h : (round G B hs S q u).move <;> simp [Succeeds]
  | cons t ts ih =>
    simp only [List.cons_append,trace]
    cases h : (round G B hs S q t).move with
    | failed => simp [Succeeds,h]
    | alone =>
      rw [ih]
      by_cases ok : Succeeds (trace G B hs (S.erase t) q ts) <;>
        simp [sc,h,ok,helpers,removed,Round.deleted,helper,erase]
    | pair w =>
      simp only
      rw [ih ((S.erase w).erase t) (q+1)]
      by_cases ok : Succeeds (trace G B hs ((S.erase w).erase t) (q+1) ts) <;>
        simp [sc,h,ok,helpers,removed,Round.deleted,helper,erase,Nat.add_assoc,Nat.add_comm]

theorem trace_length_of_success (G : SimpleGraph V) (B : Fin s→Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (ts : List V) (ok : Succeeds (trace G B hs S q ts)) :
    (trace G B hs S q ts).length=ts.length := by
  induction ts generalizing S q with
  | nil => rfl
  | cons t ts ih =>
    rw [trace] at ok ⊢
    have good := ok _ (List.mem_cons_self)
    cases h : (round G B hs S q t).move with
    | failed => contradiction
    | alone | pair =>
      simp only [h] at ok
      simp only [List.length_cons,Nat.add_right_cancel_iff]
      apply ih
      exact fun r hr=>ok r (List.mem_cons_of_mem _ hr)

def roundBit (r : Round V) : Bit := if r.move=.alone then 0 else 1

theorem parity_round (G : SimpleGraph V) (B : Fin s→Finset V) (hs : 0<s) (S : Finset V) (q : ℕ) (u : V) :
    roundBit (round G B hs S q u)=edgeParity G (star u S) := by
  simp only [edgeParity_star,roundBit,round_alone_iff,even_iff_two_dvd,←ZMod.natCast_eq_zero_iff]
  rcases bit_cases (neighborCount G S u : Bit) with h|h <;> simp [h]

/-- The U-phase word reads the helper decisions following the initially revealed targets. -/
def Matches (a : ℕ) {k : ℕ} (tr : List (Round V)) (x : Fin k→Bit) : Prop :=
  Succeeds tr ∧ (tr.drop a).map roundBit=List.ofFn x

def readWord (a k : ℕ) (tr : List (Round V)) : Option (Fin k→Bit) :=
  if h : ∃ x : Fin k→Bit, Matches a tr x then some h.choose else none

theorem readWord_iff (a : ℕ) {k : ℕ} (tr : List (Round V)) (x : Fin k→Bit) :
    readWord a k tr=some x ↔ Matches a tr x := by
  unfold readWord
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun eq=>eq ▸ h.choose_spec,fun m=>List.ofFn_injective (h.choose_spec.2.symm.trans m.2)⟩
  · rename_i h
    simp [show ¬Matches a tr x from fun m=>h ⟨x,m⟩]

theorem matches_exists (a k : ℕ) (tr : List (Round V)) (ok : Succeeds tr) (len : tr.length=a+k) :
    ∃x : Fin k→Bit, Matches a tr x := by
  let L := (tr.drop a).map roundBit
  have same : L.length=k := by simp [L,len]
  let x (i : Fin k) := L[i.val]'(by omega)
  exact ⟨x,ok,List.ext_getElem (by simp [len]) (fun i h₁ h₂=>by simp [x,L])⟩

theorem helper_word_count (tr : List (Round V)) (ok : Succeeds tr) :
    ((tr.map roundBit).filter (·=1)).length=(helpers tr).length := by
  induction tr with
  | nil => rfl
  | cons r tr ih =>
    have hr := ok r List.mem_cons_self
    have tail := ih (fun v hv=>ok v (List.mem_cons_of_mem _ hv))
    cases h : r.move with
    | failed => contradiction
    | alone | pair =>
      simpa [roundBit,h,helpers,helper,List.filterMap_cons] using tail

theorem match_helper_count (a : ℕ) {k : ℕ} (tr : List (Round V)) {x : Fin k→Bit}
    (m : Matches a tr x) :
    (helpers tr).length=(helpers (tr.take a)).length+(univ.filter fun i=>x i=1).card := by
  let after := tr.drop a
  have ok : Succeeds after := fun r hr=>m.1 r (List.mem_of_mem_drop hr)
  have h := helper_word_count after ok
  change (((tr.drop a).map roundBit).filter (·=1)).length=_ at h
  rw [m.2] at h
  have card : ((List.ofFn x).filter (·=1)).length=(univ.filter fun i=>x i=1).card := by
    rw [List.ofFn_eq_map]
    rw [List.filter_map, List.length_map]
    have ne := List.nodup_finRange k
    rw [←List.toFinset_card_of_nodup (ne.filter _)]
    congr 1
    ext i; simp
  calc
    _ = (helpers ((tr.take a)++after)).length := by rw [show tr.take a++after=tr from List.take_append_drop ..]
    _ = (helpers (tr.take a)).length+(helpers after).length := by simp [helpers]
    _ = _ := by rw [←h,card]

end
end EvenDegeneracy.UW
