import BoxDichotomy.SegmentQueries
import BoxDichotomy.Separation
import BoxDichotomy.OriginConstruction
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sigma

namespace BoxDichotomy
open Finset Sweep
open scoped Classical
noncomputable section
variable {V : Fin 2→Type*}

/-- In two coordinates the first part consists of vertical segments and the
second part of horizontal segments. -/
def planarCross (B : Family (Fin 2) V) := crossing
  (fun h:V 1=>(B 1 h).lo 0) (fun h=>(B 1 h).hi 0) (fun h=>(B 1 h).lo 1)
  (fun v:V 0=>(B 0 v).lo 1) (fun v=>(B 0 v).hi 1) (fun v=>(B 0 v).lo 0)

def pairChoice (v : V 0) (h : V 1) : (i : Fin 2)→V i := Fin.cons v (Fin.cons h (fun j=>Fin.elim0 j))

theorem planar_edge (B : Family (Fin 2) V) (dir : HasDirections B canonical) (w : ∀ i,V i) :
    Edge B w ↔ planarCross B (w 1) (w 0) := by
  rw [canonical_edge B dir]
  constructor
  · intro h
    exact ⟨(h 1 0).1,(h 1 0).2,(h 0 1).1,(h 0 1).2⟩
  · intro adj i j
    fin_cases i <;> fin_cases j
    · exact ⟨le_rfl,(B _ _).valid _⟩
    · exact adj.2.2
    · exact ⟨adj.1,adj.2.1⟩
    · exact ⟨le_rfl,(B _ _).valid _⟩

theorem planar_free (B : Family (Fin 2) V) (dir : HasDirections B canonical) (t : ℕ) (free : Free B t) :
    BipFree (planarCross B) t := by
  rintro ⟨S,W,s,w,all⟩
  apply free
  let sets := pairChoice (V:=fun i=>Finset (V i)) W S
  refine ⟨sets,fun i=>?_,fun v mem=>(planar_edge B dir v).mpr (all _ (mem 1) _ (mem 0))⟩
  fin_cases i
  · exact w
  · exact s

theorem planar_count [∀i,Fintype (V i)] (B : Family (Fin 2) V) (dir : HasDirections B canonical) :
    edgeCount B = ∑h,(univ.filter (planarCross B h)).card := by
  classical
  let e : {w // Edge B w} ≃ ((h : V 1) × {v : V 0 // planarCross B h v}) := {
    toFun w := ⟨w.val 1,⟨w.val 0,(planar_edge B dir w.val).mp w.prop⟩⟩
    invFun z := ⟨pairChoice z.2.val z.1,(planar_edge B dir _).mpr z.2.prop⟩
    left_inv w := by apply Subtype.ext; funext i; fin_cases i <;> rfl
    right_inv z := by rcases z with ⟨h,⟨v,c⟩⟩; rfl }
  have count := Fintype.card_congr e
  simp only [Fintype.card_sigma,Fintype.card_subtype] at count
  unfold edgeCount
  convert count using 1
  congr!

/-- The matching lower bound for planar horizontal and vertical segments. A family
can realize either of the two complete bipartite graphs with a part of size t−1. -/
theorem planar_lower (n : Fin 2→ℕ) (t : ℕ) (ht : 2≤t) (enough : ∀ i,t-1≤n i) :
    t*(n 0+n 1)≤4*z canonical n t := by
  letI : DecidableEq (Fin 2) := fun a b=>Classical.propDecidable (a=b)
  have a := origin_lower (canonical (P:=Fin 2)) n (0:Fin 2) 1 Fin.zero_ne_one (by omega : 0<t) (enough 0)
  have b := origin_lower (canonical (P:=Fin 2)) n (1:Fin 2) 0 Fin.zero_ne_one.symm (by omega : 0<t) (enough 1)
  have A : (univ.erase 0 : Finset (Fin 2))={1} := by ext i; fin_cases i <;> simp
  have B : (univ.erase 1 : Finset (Fin 2))={0} := by ext i; fin_cases i <;> simp
  rw [A,prod_singleton] at a
  rw [B,prod_singleton] at b
  have ht' : t≤2*(t-1) := by omega
  calc t*(n 0+n 1) ≤ (2*(t-1))*(n 0+n 1) := Nat.mul_le_mul_right _ ht'
       _ = 2*((t-1)*n 1+(t-1)*n 0) := by ring
       _ ≤ _ := by omega

end
end BoxDichotomy
