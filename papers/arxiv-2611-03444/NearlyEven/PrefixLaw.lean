import NearlyEven.PrefixCoordinates
import NearlyEven.FreshBit

namespace NearlyEven.Prefix
open Finset EvenDegeneracy.Random CliquePowers.Entropy Real
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V] {a b : V} {p : ℝ}

def emptyInstance (B : Finset V) (p : ℝ) (hp : 0≤p) (hq : p≤1) (t : ↥B→Bit) :
    Instance (↥B) p B.card where
  X := ∅
  B := univ
  disjoint := by simp
  cover := by simp
  size_X := by simp
  size_B := Fintype.card_coe _
  F := {∅}
  subsets := by simp
  family_bound := by simp; positivity
  base := ⊥
  rate v := flipRate p (t v)
  low v := by unfold flipRate; split <;> simp
  high v := by unfold flipRate; split <;> simp
  p_nonneg := hp
  p_le_one := hq

def starBit (a : V) (u : firstStar a→Bit) (v : V) : Bit :=
  if h : a=v then 0 else u (firstEdge a v h)

def oldBit (a b : V) (u : firstStar a→Bit) : Coord ↥(remaining a b)→Bit :=
  Sum.elim (fun _=>0) (fun v=>starBit a u v.val)

def tape (ab : a≠b) (u : firstStar a→Bit) (v : {e : Pair V // e∉firstStar a}→Bit)
    (i : Coord ↥(remaining a b)) : Bit := v (freshCoordinates ab i)+oldBit a b u i

/-- The once-flipped independent Bernoulli labels have their prescribed rates. -/
theorem tape_law (ab : a≠b) (hp : 0≤p) (hq : p≤1) (u : firstStar a→Bit) :
    push (iidBits p hp hq {e : Pair V // e∉firstStar a}) (tape ab u) =
      (emptyInstance (remaining a b) p hp hq (fun v=>starBit a u v.val)).law := by
  let S := remaining a b
  let d := oldBit a b u
  let J := emptyInstance S p hp hq (fun v=>starBit a u v.val)
  let F (x : Coord ↥S→Bit) (i : Coord ↥S) := x i+d i
  have inv (x : Coord ↥S→Bit) : F (F x)=x := by
    funext i
    rcases bit_cases (d i) with h|h <;> simp [F,h,add_assoc,show (1:Bit)+1=0 from rfl]
  have iffEq (x y : Coord ↥S→Bit) : F x=y ↔ x=F y :=
    ⟨fun h=>(inv x).symm.trans (congrArg F h),fun h=>(congrArg F h).trans (inv y)⟩
  change push _ (F ∘ (fun (x : {e : Pair V // e∉firstStar a}→Bit) i=>x (freshCoordinates ab i)))=J.law
  rw [←push_comp,iid_subvector]
  apply Law.ext_mass
  intro y
  rw [push_mass]
  simp only [iffEq,sum_ite_eq',mem_univ,if_true]
  change (∏i,bitMass p (y i+d i))=∏i,bitMass (J.rates i) (y i)
  apply prod_congr rfl
  intro i _
  cases i with
  | inl e => simp [d,oldBit,J,Instance.rates]
  | inr v => exact (bitMass_flip p (d (.inr v)) _).symm

theorem tape_failure (ab : a≠b) (hp : 0≤p) (hq : p≤1) (u : firstStar a→Bit) :
    let J := emptyInstance (remaining a b) p hp hq (fun v=>starBit a u v.val)
    prob (iidBits p hp hq {e : Pair V // e∉firstStar a}) (fun v=>J.fails (tape ab u v))
      ≤ failureRate p (Fintype.card V-2) := by
  intro J
  rw [←prob_after_push _ (tape ab u) J.fails,tape_law]
  exact (remaining_card ab) ▸ J.le_failureRate

end
end NearlyEven.Prefix
