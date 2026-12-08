import EvenDegeneracy.UWAnswers
import EvenDegeneracy.Random.Stars

namespace EvenDegeneracy.UW
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V]

/-- The pivot rows in the designated set of vertices (either A or U). -/
def pivotRows (A : Finset V) (tr : List (Round V)) : List (Finset (Pair V)) :=
  (tr.filter (fun r=>r.pivot∈A)).map (fun r=>star r.pivot r.remaining)

/-- All auxiliary parity queries, in round order and then in the fixed vertex order. -/
def helperRows (tr : List (Round V)) : List (Finset (Pair V)) :=
  tr.flatMap (fun r=>(r.tested.sort (·≤·)).map (fun w=>star w r.remaining))

def exposed (tr : List (Round V)) : Finset (Pair V) :=
  (tr.map fun r=>star r.pivot r.tested).toFinset.biUnion id

private theorem parity_agrees (G H : SimpleGraph V) (v : V) (S : Finset V)
    (h : edgeParity G (star v S) = edgeParity H (star v S)) :
    Even (neighborCount G S v) ↔ Even (neighborCount H S v) := by
  simp only [edgeParity_star] at h
  rw [even_iff_two_dvd,even_iff_two_dvd,←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff]
  rw [h]

/-- Conditioning on these individual edges and parity rows fixes all of the choices made. -/
theorem trace_eq_of_row_answers {s : ℕ} (G H : SimpleGraph V) (B : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (targets : List V) (A U : Finset V)
    (tr : List (Round V)) (ht : trace G B hs S q targets=tr)
    (parts : ∀r∈tr,r.pivot∈A ∨ r.pivot∈U)
    (raw : ∀e∈exposed tr, encode G e=encode H e)
    (rows : ∀R∈pivotRows A tr ++ pivotRows U tr ++ helperRows tr,
      edgeParity G R=edgeParity H R) : trace H B hs S q targets=tr := by
  rw [←ht]
  symm
  apply trace_eq_of_agrees
  rw [ht]
  intro r hr
  refine ⟨parity_agrees _ _ _ _ (rows _ ?_),?_⟩
  · rcases parts r hr with ha|hu
    · simp only [List.mem_append]
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simpa using ha⟩,rfl⟩))
    · simp only [List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simpa using hu⟩,rfl⟩))
  · intro w hw
    refine ⟨?_,parity_agrees _ _ _ _ (rows _ ?_)⟩
    · by_cases eq : r.pivot=w
      · rw [eq]; simp
      · let e := pair r.pivot w eq
        have he : e∈star r.pivot r.tested := (mem_star ..).mpr ⟨w,hw,rfl⟩
        have rmem : star r.pivot r.tested ∈ (tr.map fun z=>star z.pivot z.tested).toFinset :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)
        have eEq := raw e (Finset.mem_biUnion.mpr ⟨_,rmem,he⟩)
        simpa [e,pair,encode] using (show encode G e=1 ↔ encode H e=1 by rw [eEq])
    · apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨w,by simpa using hw,rfl⟩⟩

end
end EvenDegeneracy.UW
