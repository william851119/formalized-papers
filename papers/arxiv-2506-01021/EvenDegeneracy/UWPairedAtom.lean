import EvenDegeneracy.UWQueries

namespace EvenDegeneracy.UW
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ}

structure Experiment (V : Type*) (s : ℕ) where
  blocks : Fin s→Finset V
  hs : 0<s
  targets : List V

def Experiment.run (E : Experiment V s) (G : SimpleGraph V) := trace G E.blocks E.hs univ 0 E.targets

def parityQueries (tr : List (Round V)) := (pivotRows univ tr ++ helperRows tr).toFinset

private theorem replay_base (E : Experiment V s) (G H : SimpleGraph V)
    (raw : ∀e∈exposed (E.run G),encode G e=encode H e)
    (par : ∀R∈parityQueries (E.run G),edgeParity G R=edgeParity H R) :
    E.run H=E.run G := by
  apply trace_eq_of_row_answers G H E.blocks E.hs univ 0 E.targets univ ∅ (E.run G) rfl
    (fun _ _=>Or.inl (mem_univ _)) raw
  intro R hr
  apply par
  have emp : pivotRows (∅ : Finset V) (E.run G)=[] := by simp [pivotRows]
  simpa [parityQueries,emp] using hr

private def readings {X : Type*} [DecidableEq X] (S : Finset X) (f : X→Bit) (x : X) :=
  if x∈S then some (f x) else none

private theorem readings_eq {X : Type*} [DecidableEq X] (S : Finset X) (f g : X→Bit) :
    readings S f=readings S g ↔ ∀x∈S,f x=g x := by
  constructor
  · intro h x hx; simpa [readings,hx] using congrFun h x
  · intro h; funext x; by_cases hx : x∈S <;> simp [readings,hx,h]

abbrev Histories (V : Type*) := List (Round V) × List (Round V)
def rawInfo (tr : Histories V) (more : Histories V → Finset (Pair V)) :=
  exposed tr.1 ∪ exposed tr.2 ∪ more tr
def rowInfo (tr : Histories V) (more : Histories V → Finset (Finset (Pair V))) :=
  parityQueries tr.1 ∪ parityQueries tr.2 ∪ more tr

/-- Two actual runs on the same graph and any subsequent queries determined by both transcripts. -/
def pairedObservation (E F : Experiment V s) (raw : Histories V → Finset (Pair V))
    (par : Histories V → Finset (Finset (Pair V))) (G : SimpleGraph V) :=
  let tr := (E.run G,F.run G)
  (tr,readings (rawInfo tr raw) (encode G),readings (rowInfo tr par) (edgeParity G))

/-- Frozen graph observations describe the exact atom of the paired adaptive experiment. -/
theorem pairedObservation_iff (E F : Experiment V s) (raw : Histories V → Finset (Pair V))
    (par : Histories V → Finset (Finset (Pair V))) (G H : SimpleGraph V) :
    pairedObservation E F raw par G=pairedObservation E F raw par H ↔
      (∀e∈rawInfo (E.run G,F.run G) raw,encode G e=encode H e) ∧
      ∀R∈rowInfo (E.run G,F.run G) par,edgeParity G R=edgeParity H R := by
  let g := (E.run G,F.run G)
  let h := (E.run H,F.run H)
  change (g,readings (rawInfo g raw) (encode G),readings (rowInfo g par) (edgeParity G))=
    (h,readings (rawInfo h raw) (encode H),readings (rowInfo h par) (edgeParity H)) ↔ _
  constructor
  · intro eq
    have tr : g=h := congrArg Prod.fst eq
    rw [←tr] at eq
    obtain ⟨a,b⟩ := Prod.mk.inj (Prod.mk.inj eq).2
    exact ⟨(readings_eq ..).mp a,(readings_eq ..).mp b⟩
  · rintro ⟨a,b⟩
    have e := replay_base E G H (fun x hx=>a x (mem_union_left _ (mem_union_left _ hx)))
      (fun x hx=>b x (mem_union_left _ (mem_union_left _ hx)))
    have f := replay_base F G H (fun x hx=>a x (mem_union_left _ (mem_union_right _ hx)))
      (fun x hx=>b x (mem_union_left _ (mem_union_right _ hx)))
    have tr : h=g := Prod.ext e f
    rw [tr]; congr 1
    exact Prod.ext ((readings_eq ..).mpr a) ((readings_eq ..).mpr b)

end
end EvenDegeneracy.UW
