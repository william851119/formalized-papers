import EvenDegeneracy.Stars.RectangleLaw
import EvenDegeneracy.Random.Failure

namespace EvenDegeneracy.Stars
open Finset Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {Ω V J Y : Type*} [Fintype Ω] [Fintype V] [LinearOrder V]
variable [Fintype J] [DecidableEq J] [Fintype Y]

/-- Conditioning on the fibre of a particular realized observation. -/
def atValue {Z : Type*} (P : Law Ω) (f : Ω→Z) (x : Ω) (positive : 0<P.mass x) :=
  condition P (fun o=>f o=f x) (positive.trans_le (mass_le_prob P _ rfl))

theorem atValue_congr {A B : Type*} (P : Law Ω) {f : Ω→A} {g : Ω→B} (x : Ω)
    (positive : 0<P.mass x) (eq : ∀o,f o=f x ↔ g o=g x) :
    atValue P f x positive=atValue P g x positive := by
  apply Law.ext_mass
  intro o
  simp only [atValue,condition,eq]

private theorem atValue_positive {A : Type*} (P : Law Ω) (f : Ω→A) (x : Ω) (pos : 0<P.mass x) :
    0<(atValue P f x pos).mass x := by
  change 0<(if f x=f x then P.mass x else 0)/_
  rw [if_pos rfl]
  exact div_pos pos (pos.trans_le (mass_le_prob P _ rfl))

theorem atValue_pair {A B : Type*} (P : Law Ω) (f : Ω→A) (g : Ω→B) (x : Ω) (pos : 0<P.mass x) :
    atValue (atValue P f x pos) g x (atValue_positive P f x pos) =
      atValue P (fun o=>(f o,g o)) x pos := by
  have hf := pos.trans_le (mass_le_prob P (fun o=>f o=f x) rfl)
  apply Law.ext_mass
  intro o
  simp only [atValue]
  change (if g o=g x then _ else 0)/prob (condition P _ _) _ = _
  rw [prob_condition]
  simp only [condition,Prod.mk.injEq]
  have eq : (fun a=>f a=f x ∧ g a=g x)=(fun a=>g a=g x ∧ f a=f x) := funext fun _=>propext and_comm
  rw [eq]
  by_cases a : f o=f x <;> by_cases b : g o=g x <;> simp [a,b,div_div_div_cancel_right₀ hf.ne']

def edgeLaw (V : Type*) [Fintype V] [DecidableEq V] (p : ℝ) (hp : 0<p) (hq : p<1) :=
  iidBits p hp.le hq.le (Pair V)

theorem edgeLaw_positive {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ) (hp : 0<p) (hq : p<1)
    (x : Pair V→Bit) : 0<(edgeLaw V p hp hq).mass x :=
  prod_pos (fun _ _=>by unfold bitMass; split <;> first | exact hp | exact sub_pos.mpr hq)

/-- Adding the parity vector to a base observation changes a retained outside
observation by at most 2ε, given the rectangular degree law and the known parity sum. -/
theorem remove_rectangle {A : Type*} {p ε : ℝ} (hp : 0<p) (hq : p<1) (small : ε<1/2)
    (T : Finset (Pair V)) (R : J→Finset (Pair V)) (fixed : FixParityUniform ε
      (push (iidBits p hp.le hq.le T) (innerRows T R)) 0)
    (base : (Pair V→Bit)→A) (out : (Pair V→Bit)→Y)
    (baseOutside : ∀u v,outside T u=outside T v → base u=base v)
    (outOutside : ∀u v,outside T u=outside T v → out u=out v)
    (known : ∀u v,base u=base v → ∑j,fullRows R u j=∑j,fullRows R v j)
    (x : Pair V→Bit) :
    let P := edgeLaw V p hp hq
    let pos := edgeLaw_positive p hp hq x
    Close (2*ε) (push (atValue P (fun o=>(base o,fullRows R o)) x pos) out)
      (push (atValue P base x pos) out) := by
  let P := edgeLaw V p hp hq
  let pos := edgeLaw_positive p hp hq x
  let Q := atValue P base x pos
  let xout := outside T
  let fill (v : {i // i∉T}→Bit) := merge T (fun _=>0) v
  have undo (v) : xout (fill v)=v := funext fun i=>merge_outside T (fun _=>0) v i i.prop
  have baseEq (o) := baseOutside o (fill (xout o)) (undo (xout o)).symm
  let C (v) := base (fill v)=base x
  have event : (fun o=>C (xout o))=(fun o=>base o=base x) :=
    funext fun o=>propext (by dsimp [C]; rw [←baseEq])
  have live : 0<prob P (fun o=>C (xout o)) := event ▸ pos.trans_le (mass_le_prob P _ rfl)
  have split := conditioned_split p hp.le hq.le T C live
  change Independent (condition P _ live) xout (inside T) ∧ push (condition P _ live) (inside T)=_ at split
  have identified : condition P _ live=Q := by
    apply Law.ext_mass
    intro o
    simp only [Q,atValue,condition,event,show C (xout o) ↔ base o=base x from Iff.of_eq (congrFun event o)]
  rw [identified] at split
  obtain ⟨ind,inner⟩ := split
  let z := innerRows T R ∘ inside T
  have iid : FixParityUniform ε (push Q z) 0 := by
    rw [show push Q z=push (push Q (inside T)) (innerRows T R) from (push_comp ..).symm,inner]
    exact fixed
  have sumEq (o) : outerRows T R (xout o)+z o=fullRows R o := split_rows ..
  let rows := fun o=>outerRows T R (xout o)+z o
  have changed : rows=fullRows R := funext sumEq
  have liveRows : 0<prob Q (fun o=>rows o=fullRows R x) := (atValue_positive P base x pos).trans_le
    (mass_le_prob Q _ (sumEq x))
  have close := drop_noise Q xout z (outerRows T R) (independent_map_right Q _ _ ind _) small iid
    (fullRows R x) liveRows (fun o pm => by
      simp only [sumEq]
      apply known
      by_contra ne
      simp [Q,atValue,condition,ne] at pm)
  change Close (2*ε) (push (condition Q (fun o=>rows o=fullRows R x) liveRows) xout) (push Q xout) at close
  simp only [changed] at close
  let out' (v) := out (fill v)
  have project := push_close _ _ out' (by linarith : 2*ε<1) close
  have oEq : out' ∘ xout=out := funext fun o => outOutside _ _ (undo _)
  rw [push_comp,push_comp,oEq] at project
  change Close _ (push (atValue P (fun o=>(base o,fullRows R o)) x pos) out) (push Q out)
  rw [←atValue_pair P base (fullRows R) x pos]
  exact project

end
end EvenDegeneracy.Stars
