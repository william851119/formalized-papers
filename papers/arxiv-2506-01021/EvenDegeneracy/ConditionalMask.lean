import EvenDegeneracy.ConditionalRows

namespace EvenDegeneracy.Random
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

/-- Revealing an event in one independent block preserves the other block
and leaves the two blocks independent under the conditional law. -/
theorem conditioned_blocks (P : Law Ω) (f : Ω → X) (g : Ω → Y) (ind : Independent P f g)
    (E : X → Prop) (live : 0<prob P (fun o => E (f o))) :
    let Q := condition P (fun o => E (f o)) live
    push Q g=push P g ∧ Independent Q f g := by
  classical
  let Q := condition P (fun o => E (f o)) live
  have pair : push Q (fun o => (f o,g o)) = independentPair (push Q f) (push P g) := by
    apply Law.ext_mass
    rintro ⟨x,y⟩
    change prob Q (fun o => (f o,g o)=(x,y)) = (push Q f).mass x*(push P g).mass y
    simp only [Q,prob_condition,Prod.mk.injEq,prob_push]
    by_cases yes : E x
    · have both : (fun o => (f o=x ∧ g o=y) ∧ E (f o))=(fun o => f o=x ∧ g o=y) := by
        funext o
        apply propext
        exact ⟨And.left,fun h => ⟨h,h.1 ▸ yes⟩⟩
      have one : (fun o => f o=x ∧ E (f o))=(fun o => f o=x) := by
        funext o
        apply propext
        exact ⟨And.left,fun h => ⟨h,h ▸ yes⟩⟩
      rw [both,one,independent_mass P f g ind,prob_push,prob_push]
      ring
    · have no (o : Ω) : f o=x → ¬E (f o) := fun h => h ▸ yes
      have both (o) : ¬((f o=x ∧ g o=y) ∧ E (f o)) := fun h => no o h.1.1 h.2
      have one (o) : ¬(f o=x ∧ E (f o)) := fun h => no o h.1 h.2
      simp [prob,both,one]
  have second := congrArg (fun R => push R Prod.snd) pair
  rw [push_comp,independentPair_snd] at second
  change push Q g=push P g at second
  exact ⟨second,by rw [Independent,second]; exact pair⟩

variable {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}

/-- Claims 4.8 and 4.9 first fix raw edges. All individual edges already
exposed belong to T. The complementary edges supply the private bits
in Lemma 4.4, even after conditioning on the exposed values. -/
theorem conditional_mask_rows {p η : ℝ} (hp : 0≤p) (hq : p≤1) (T : Finset I) (A : Fin r→Finset I)
    (transformed : Transformed η (fun j => A j \ T)) (small : (r:ℝ)*exp (-2*η*pStar p)<1/2)
    (E : (T → Bit) → Prop) (live : 0<prob (iidBits p hp hq I) (fun x => E (inside T x))) :
    let Q := condition (iidBits p hp hq I) (fun x => E (inside T x)) live
    let ε := (r:ℝ)*exp (-2*η*pStar p)
    UniformBits ε (push Q (parityVector A)) ∧
      ∀ v : Fin r → Bit, ∀ pos : 0<prob Q (fun x => parityVector A x=v),
        Affected (2*ε) Q (inside T) (fun x => parityVector A x=v) pos := by
  let P := iidBits p hp hq I
  let Q := condition P (fun x => E (inside T x)) live
  let noise := noiseOutside T A ∘ outside T
  have independent := independent_map_right P (inside T) (outside T) (independent_coordinates p hp hq T)
    (noiseOutside T A)
  obtain ⟨same,ind⟩ := conditioned_blocks P (inside T) noise independent E live
  change push Q noise=push P noise at same
  have law : UniformBits ((r:ℝ)*exp (-2*η*pStar p)) (push Q noise) := by
    rw [same,show noise=parityVector (fun j => A j \ T) from funext (noise_eq T A)]
    exact corollary3_12 hp hq _ transformed (by linarith)
  have row : (fun x => shiftInside T A (inside T x)+noise x)=parityVector A := funext (mask_eq T A)
  refine ⟨?_,?_⟩
  · simpa only [row] using lemma3_13_uniform Q (inside T) noise ind (shiftInside T A) law
  · intro v pos
    have eq := congrArg (fun f x => f x=v) row
    have pos' : 0<prob Q (fun x => shiftInside T A (inside T x)+noise x=v) := eq ▸ pos
    simpa only [eq] using lemma3_13_affected Q (inside T) noise ind (shiftInside T A) small law v pos'

end
end EvenDegeneracy.Random
