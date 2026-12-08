import NearlyEven.ScanTransfer
import NearlyEven.SelectedBound
import NearlyEven.Subvector

namespace NearlyEven.Scan
open Finset EvenDegeneracy EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V]

omit [Fintype V] in
theorem remaining_congr (S : Finset V) {a b : Labels V}
    (same : ∀T⊆S,∀x∈S\T,a T x=b T x) : remaining S a=remaining S b := by
  have states (k : ℕ) : state S a k=state S b k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [state_step,state_step]
      simp only [pivot,ih,choice_congr (same _ (state_sub S b k))]
  exact congrArg (fun T=>S\T) (states S.card)

omit [Fintype V] in
theorem edgeCoord_fresh (A S : Finset V) {x y : V} (ne : x≠y) :
    edgeCoord x y∈freshCoords A S ↔ (x∈A ∧ y∈S) ∨ (y∈A ∧ x∈S) := by
  simp only [edgeCoord,dif_neg ne,fresh_edge,UW.pair_between_iff _ (rfl : (pair x y ne).val=s(x,y))]

omit [Fintype V] in
theorem remaining_local (S : Finset V) {u v : Tape V}
    (same : ∀i∈freshCoords S S,u i=v i) : remaining S (tapeLabels u)=remaining S (tapeLabels v) := by
  apply remaining_congr
  intro T sub x hx
  have xs := (mem_sdiff.mp hx).1
  unfold tapeLabels
  rw [same (.inr x) ((fresh_vertex ..).mpr xs)]
  congr 1
  apply sum_congr rfl
  intro y hy
  by_cases ne : x=y
  · simp [tapeEdge,ne]
  · simp only [tapeEdge,if_neg ne]
    exact same _ ((edgeCoord_fresh S S ne).mpr (Or.inl ⟨xs,sub hy⟩))

/-- Coordinates outside the scan can be given any admissible rate when
applying the scan estimate to an observation on S. -/
theorem localize_rates (S A : Finset V) (sub : A⊆S) (P : Finset V→Prop)
    (θ : Coord V→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) {q p c : ℝ}
    (hp : 0≤p) (hp' : p≤1) (within : q≤p ∧ p≤1-q)
    (fresh : ∀i∈freshCoords A S,q≤θ i ∧ θ i≤1-q)
    (bound : ∀(ψ : Coord V→ℝ) (lψ : ∀i,0≤ψ i) (hψ : ∀i,ψ i≤1), RandomPart ψ A q →
      prob (bitPi ψ lψ hψ) (fun u=>P (remaining S (tapeLabels u)))≤c) :
    prob (bitPi θ lo hi) (fun u=>P (remaining S (tapeLabels u)))≤c := by
  let L := freshCoords S S
  let ψ (i : Coord V) := if i∈L then θ i else p
  have lψ (i) : 0≤ψ i := by dsimp [ψ]; split <;> first | apply lo | exact hp
  have hψ (i) : ψ i≤1 := by dsimp [ψ]; split <;> first | apply hi | exact hp'
  rw [prob_congr_rates lo hi lψ hψ L _ (fun _ _ h=>by rw [remaining_local S h])
    (fun i m=>by simp [ψ,m])]
  apply bound
  constructor
  · intro x y hy ne
    by_cases m : edgeCoord x y∈L
    · have ends := (edgeCoord_fresh S S ne).mp m
      have xs : x∈S := by tauto
      simpa [ψ,m] using fresh _ ((edgeCoord_fresh A S ne).mpr (Or.inr ⟨hy,xs⟩))
    · simpa [ψ,m] using within
  · intro x hx
    have m : Sum.inr x∈L := (fresh_vertex ..).mpr (sub hx)
    simpa [ψ,m] using fresh (.inr x) ((fresh_vertex ..).mpr hx)

end
end NearlyEven.Scan
