import ConvexHoles.Basic

namespace ConvexHoles

/-- The oriented doubled area of an ordered planar triple. -/
def planarOrientation (p q r : Space 2) : ℝ :=
  (q 0-p 0)*(r 1-p 1) - (q 1-p 1)*(r 0-p 0)

def evenPosition {n : ℕ} (i : Fin ((n+1)/2)) : Fin n :=
  ⟨2*i.val,by have := i.isLt; omega⟩

def oddPosition {n : ℕ} (i : Fin (n/2)) : Fin n :=
  ⟨2*i.val+1,by have := i.isLt; omega⟩

/-- All points of the upper family are above every line spanned by a pair in
the lower family, and conversely for every pair in the upper family. Both
families are indexed from left to right. -/
def DeepBelow {m n : ℕ} (low : Fin m → Space 2) (high : Fin n → Space 2) : Prop :=
  (∀ i j, i<j → ∀ k, 0<planarOrientation (low i) (low j) (high k)) ∧
  (∀ i j, i<j → ∀ k, planarOrientation (high i) (high j) (low k)<0)

/-- Planar Horton sets in the recursive alternating-index convention. Either
relative vertical orientation is permitted at each split. -/
inductive PlanarHorton : {n : ℕ} → (Fin n → Space 2) → Prop
  | small {n : ℕ} (H : Fin n → Space 2) (size : n≤2) (ordered : StrictMono (fun i => H i 0)) :
      PlanarHorton H
  | split {n : ℕ} (H : Fin n → Space 2) (size : 2<n) (ordered : StrictMono (fun i => H i 0))
      (evens : PlanarHorton (H ∘ evenPosition)) (odds : PlanarHorton (H ∘ oddPosition))
      (separated : DeepBelow (H ∘ evenPosition) (H ∘ oddPosition) ∨
        DeepBelow (H ∘ oddPosition) (H ∘ evenPosition)) : PlanarHorton H

/-- The final open conjecture. A choice of injective labels into V identifies
the orientations of all triples with those of the n-point Horton set. -/
def planarHortonOrderConjecture : Prop :=
  ∀ n l : ℕ, ∃ N : ℕ, ∀ V : Finset (Space 2), N≤V.card → GeneralPosition V → HoleFree V l →
    ∃ H : Fin n → Space 2, PlanarHorton H ∧ ∃ e : Fin n ↪ ↥V, ∀ i j k : Fin n,
      0<planarOrientation (H i) (H j) (H k) ↔
        0<planarOrientation (e i).val (e j).val (e k).val

end ConvexHoles
