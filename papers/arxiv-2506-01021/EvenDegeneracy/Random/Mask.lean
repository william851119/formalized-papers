import EvenDegeneracy.Random.Coordinates
import EvenDegeneracy.Random.Transform

namespace EvenDegeneracy.Random
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}

def shiftInside (T : Finset I) (A : Fin r→Finset I) (u : ↥T→Bit) :=
  parityVector A (merge T u (fun _=>0))

def noiseOutside (T : Finset I) (A : Fin r→Finset I) (v : {i // i∉T}→Bit) :=
  parityVector A (merge T (fun _=>0) v)

omit [Fintype I] in
theorem noise_eq (T : Finset I) (A : Fin r→Finset I) (x : I→Bit) :
    noiseOutside T A (outside T x)=parityVector (fun j=>A j\T) x := by
  funext j
  simp only [noiseOutside,parityVector]
  have set : A j\T=(A j).filter (fun i=>i∉T) := by ext i; simp
  rw [set,sum_filter]
  exact sum_congr rfl (fun i _=>by by_cases h:i∈T <;> simp [merge,h,outside])

omit [Fintype I] in
theorem mask_eq (T : Finset I) (A : Fin r→Finset I) (x : I→Bit) :
    shiftInside T A (inside T x)+noiseOutside T A (outside T x)=parityVector A x := by
  funext j
  simp only [shiftInside,noiseOutside,Pi.add_apply,parityVector,←sum_add_distrib]
  exact sum_congr rfl (fun i _=>by by_cases h:i∈T <;> simp [merge,h,inside,outside])

/-- Lemmas 3.12 and 3.13 applied to a collection of raw edge indicators and a sequence of parity queries. -/
theorem mask_affected {p η : ℝ} (hp : 0≤p) (hq : p≤1) (T : Finset I) (A : Fin r→Finset I)
    (transformed : Transformed η (fun j=>A j\T)) (small : (r:ℝ)*exp (-2*η*pStar p)<1/2)
    (s : Fin r→Bit) (live : 0<prob (iidBits p hp hq I) (fun x=>parityVector A x=s)) :
    Affected (2*((r:ℝ)*exp (-2*η*pStar p))) (iidBits p hp hq I) (inside T) (fun x=>parityVector A x=s) live := by
  let P := iidBits p hp hq I
  let z := noiseOutside T A ∘ outside T
  have ind : Independent P (inside T) z :=
    independent_map_right P _ _ (independent_coordinates p hp hq T) _
  have eq : z=parityVector (fun j=>A j\T) := funext (noise_eq T A)
  have unif : UniformBits ((r:ℝ)*exp (-2*η*pStar p)) (push P z) := by
    rw [eq]
    exact corollary3_12 hp hq _ transformed (by linarith)
  have event : (fun x=>shiftInside T A (inside T x)+z x=s)=(fun x=>parityVector A x=s) :=
    funext (fun x=>congrArg (·=s) (mask_eq T A x))
  have pos : 0<prob P (fun x=>shiftInside T A (inside T x)+z x=s) := event ▸ live
  have affected := lemma3_13_affected P (inside T) z ind (shiftInside T A) small unif s pos
  simpa only [event] using affected

end
end EvenDegeneracy.Random
