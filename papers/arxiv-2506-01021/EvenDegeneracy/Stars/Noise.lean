import EvenDegeneracy.Random.Events

namespace EvenDegeneracy.Stars
open Finset Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]

/-- Condition the two blocks of independent edge coordinates on arbitrary
information in the outside block. The inside block retains its iid law. -/
theorem conditioned_split (p : ℝ) (hp : 0≤p) (hq : p≤1) (T : Finset I)
    (base : ({i : I // i∉T}→Bit) → Prop)
    (live : 0<prob (iidBits p hp hq I) (fun o=>base (outside T o))) :
    let Q := condition (iidBits p hp hq I) (fun o=>base (outside T o)) live
    Independent Q (outside T) (inside T) ∧ push Q (inside T)=iidBits p hp hq (↥T) := by
  let P := iidBits p hp hq I
  let B := fun o => base (outside T o)
  let Q := condition P B live
  have before := independent_coordinates p hp hq T
  have old (x : {i : I // i∉T}→Bit) (z : ↥T→Bit) :
      prob P (fun o=>outside T o=x ∧ inside T o=z) =
      (push P (outside T)).mass x * (iidBits p hp hq (↥T)).mass z := by
    rw [show (fun o=>outside T o=x ∧ inside T o=z)=(fun o=>inside T o=z ∧ outside T o=x)
      by funext _; exact propext and_comm,independent_mass P _ _ before,iid_inside,mul_comm]
  have joint (x : {i : I // i∉T}→Bit) (z : ↥T→Bit) :
      prob Q (fun o=>outside T o=x ∧ inside T o=z) =
      (push Q (outside T)).mass x * (iidBits p hp hq (↥T)).mass z := by
    have base_x : ∀o,outside T o=x → (B o ↔ base x) := fun _ eq => by simp [B,eq]
    rw [prob_push,prob_condition,prob_condition]
    by_cases bx : base x
    · have elim (o : I→Bit) : (outside T o=x ∧ B o) ↔ outside T o=x :=
        ⟨And.left,fun h=>⟨h,(base_x o h).mpr bx⟩⟩
      have both (o : I→Bit) : ((outside T o=x ∧ inside T o=z) ∧ B o) ↔ outside T o=x ∧ inside T o=z :=
        ⟨And.left,fun h=>⟨h,(base_x o h.1).mpr bx⟩⟩
      simp only [elim,both,old,←prob_push]
      ring
    · have impossible (o : I→Bit) : ¬(outside T o=x ∧ B o) := fun h=>bx ((base_x o h.1).mp h.2)
      have both (o : I→Bit) : ¬((outside T o=x ∧ inside T o=z) ∧ B o) :=
        fun h=>impossible o ⟨h.1.1,h.2⟩
      simp [prob,impossible,both]
  have pair : push Q (fun o=>(outside T o,inside T o)) =
      independentPair (push Q (outside T)) (iidBits p hp hq (↥T)) := by
    apply Law.ext_mass
    rintro ⟨x,z⟩
    simpa only [prob_push,Prod.mk.injEq,independentPair] using joint x z
  have marginal := congrArg (fun R=>push R Prod.snd) pair
  rw [push_comp,independentPair_snd] at marginal
  exact ⟨show Independent Q _ _ by rw [Independent,pair,←marginal]; rfl,marginal⟩

/-- Application of the fixed-parity conditioning lemma with the parity sum
already determined by the base revelation. -/
theorem drop_noise {Ω A Z : Type*} [Fintype Ω] [Fintype A] [Fintype Z] [DecidableEq Z]
    (P : Law Ω) (f : Ω→A) (noise : Ω→Vector Z) (shift : A→Vector Z) (ind : Independent P f noise)
    {ε : ℝ} (small : ε<1/2) (fixed : FixParityUniform ε (push P noise) 0)
    (y : Vector Z) (live : 0<prob P (fun o=>shift (f o)+noise o=y))
    (known : ∀o,0<P.mass o → (∑j,(shift (f o)+noise o) j)=∑j,y j) :
    Affected (2*ε) P f (fun o=>shift (f o)+noise o=y) live := by
  let E := fun o => (∑j,(shift (f o)+noise o) j)=∑j,y j
  have certain : prob P E=1 := (prob_congr_support P E (fun _=>True)
    (fun o h=>iff_true_intro (known o h))).trans (prob_true P)
  have pos : 0<prob P E := certain ▸ zero_lt_one
  have same : condition P E pos=P := by
    apply Law.ext_mass
    intro o
    by_cases h : 0<P.mass o
    · simp [condition,certain,show E o from known o h]
    · have zero := le_antisymm (not_lt.mp h) (P.nonneg o)
      simp [condition,zero]
  have bound := lemma3_14 P f noise ind shift small fixed y live pos
  change Close (2*ε) _ (push (condition P E pos) f) at bound
  rwa [same] at bound

end
end EvenDegeneracy.Stars
