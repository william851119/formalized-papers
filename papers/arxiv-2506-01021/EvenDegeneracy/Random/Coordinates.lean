import EvenDegeneracy.Random.Product
import EvenDegeneracy.Random.Observation

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def inside (T : Finset I) (x : I→Bit) (i : ↥T) := x i
def outside (T : Finset I) (x : I→Bit) (i : {i // i∉T}) := x i

theorem iid_split_law (p : ℝ) (hp : 0≤p) (hq : p≤1) (T : Finset I) :
    push (iidBits p hp hq I) (fun x=>(inside T x,outside T x)) =
      independentPair (iidBits p hp hq (↥T)) (iidBits p hp hq {i // i∉T}) := by
  apply Law.ext_mass
  rintro ⟨u,v⟩
  rw [prob_push,prob_indicator,iid_split p hp hq T]
  have fst (w z) : inside T (merge T w z)=w := funext (merge_inside T w z)
  have snd (w z) : outside T (merge T w z)=z := funext (fun i=>merge_outside T w z i i.property)
  simp only [fst,snd,Prod.mk.injEq,independentPair]
  simp [ite_and,mul_ite,mul_comm]

theorem independentPair_fst {X Z : Type*} [Fintype X] [Fintype Z] (P : Law X) (Q : Law Z) :
    push (independentPair P Q) Prod.fst = P := by
  apply Law.ext_mass
  intro x
  simp [push_mass,independentPair,Fintype.sum_prod_type,←mul_sum,Q.total]

theorem independentPair_snd {X Z : Type*} [Fintype X] [Fintype Z] (P : Law X) (Q : Law Z) :
    push (independentPair P Q) Prod.snd = Q := by
  apply Law.ext_mass
  intro z
  simp [push_mass,independentPair,Fintype.sum_prod_type,←sum_mul,P.total]

theorem iid_inside (p : ℝ) (hp : 0≤p) (hq : p≤1) (T : Finset I) :
    push (iidBits p hp hq I) (inside T) = iidBits p hp hq (↥T) := by
  have h := congrArg (fun Q=>push Q Prod.fst) (iid_split_law p hp hq T)
  rwa [push_comp,independentPair_fst] at h

theorem iid_outside (p : ℝ) (hp : 0≤p) (hq : p≤1) (T : Finset I) :
    push (iidBits p hp hq I) (outside T) = iidBits p hp hq {i // i∉T} := by
  have h := congrArg (fun Q=>push Q Prod.snd) (iid_split_law p hp hq T)
  rwa [push_comp,independentPair_snd] at h

theorem independent_coordinates (p : ℝ) (hp : 0≤p) (hq : p≤1) (T : Finset I) :
    Independent (iidBits p hp hq I) (inside T) (outside T) := by
  rw [Independent,iid_inside,iid_outside,iid_split_law]

/-- After revealing any fixed set of edge indicators, all remaining indicators retain their joint product law. -/
theorem condition_coordinates (p : ℝ) (hp : 0≤p) (hq : p≤1) (T : Finset I) (u : ↥T→Bit)
    (live : 0<prob (iidBits p hp hq I) (fun x=>inside T x=u)) :
    push (condition (iidBits p hp hq I) (fun x=>inside T x=u) live) (outside T) =
      iidBits p hp hq {i // i∉T} := by
  let P := iidBits p hp hq I
  apply Law.ext_mass
  intro v
  rw [prob_push,prob_condition]
  have event : (fun x=>outside T x=v ∧ inside T x=u) = (fun x=>inside T x=u ∧ outside T x=v) :=
    funext (fun _=>propext and_comm)
  rw [event,independent_mass P _ _ (independent_coordinates p hp hq T),prob_push P (inside T),
    show push P (outside T)=_ from iid_outside p hp hq T]
  exact mul_div_cancel_left₀ _ live.ne'

end
end EvenDegeneracy.Random
