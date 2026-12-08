import ColorfulKK.Basic
import Mathlib.Tactic.FinCases

namespace ColorfulKK.Graph
open CliquePowers CliquePowers.Entropy Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ} (G : Graph V r)

def pair (i j : Fin k) (x : G.Sample k) := (G.vertex i x,G.vertex j x)

def edgeColor (i j : Fin k) (x : G.Sample k) := G.color (G.vertex i x) (G.vertex j x)

omit [DecidableEq V] in
theorem edgeColor_comm (i j : Fin k) (x : G.Sample k) : G.edgeColor i j x=G.edgeColor j i x :=
  G.symm ..

theorem pair_symmetric {P : Law (G.Sample k)} (h : G.Symmetric P)
    {i j u v : Fin k} (ij : i≠j) (uv : u≠v) :
    push P (G.pair i j)=push P (G.pair u v) := by
  let a := Equiv.swap i u
  have au : a i=u := Equiv.swap_apply_left ..
  have ne : u≠a j := fun eq=>ij (a.injective (au.trans eq))
  let e := a.trans (Equiv.swap (a j) v)
  have ei : e i=u := by simp [e,au,Equiv.swap_apply_of_ne_of_ne ne uv]
  have ej : e j=v := by simp [e]
  calc
    _ = push (push P (Ordered.reindex e)) (G.pair i j) := by rw [h e]
    _ = _ := by rw [push_comp]; congr 1; funext x; exact Prod.ext (congrArg (Ordered.tuple x) ei)
                                                          (congrArg (Ordered.tuple x) ej)

end
end ColorfulKK.Graph

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

abbrev Ω := G.Sample 3

/-- The untouched positions, followed in look by exactly the color constraints
specified on page 13 of the source. Positions are numbered from zero. -/
def rest : Fin 3→Ω G→V×V := ![G.pair 1 2,G.pair 0 2,G.pair 0 1]

def labels : Fin 3→Ω G→Option (Fin r)×Option (Fin r) :=
  ![fun x=>(G.edgeColor 0 1 x,G.edgeColor 0 2 x),fun x=>(G.edgeColor 0 1 x,none),fun _=>(none,none)]

def look (i : Fin 3) (x : Ω G) := (rest G i x,labels G i x)

def h1 (P : Law (Ω G)) := nats (push P (G.vertex 0))
def h2 (P : Law (Ω G)) := given P (G.vertex 1) (G.vertex 0)
def h3 (P : Law (Ω G)) := given P (G.vertex 2) (rest G 2)
def colorInfo (P : Law (Ω G)) (i : Fin 3) := given P (labels G i) (rest G i)

omit [DecidableEq V] in
theorem rest_joint_injective (i : Fin 3) :
    Function.Injective (fun x : Ω G=>(rest G i x,G.vertex i x)) := by
  intro x y eq
  have f := congrArg Prod.fst eq
  have s := congrArg Prod.snd eq
  have u := congrArg Prod.fst f
  have v := congrArg Prod.snd f
  apply Ordered.tuple_distinguishes
  funext j
  fin_cases i <;> fin_cases j <;> first | exact s | exact u | exact v

theorem given_rest (P : Law (Ω G)) (i : Fin 3) :
    given P (G.vertex i) (rest G i)=nats P-nats (push P (rest G i)) := by
  rw [given,nats_push_inj _ _ (rest_joint_injective G i)]

theorem given_rest_eq {P : Law (Ω G)} (sym : G.Symmetric P) (i : Fin 3) :
    given P (G.vertex i) (rest G i)=h3 G P := by
  rw [h3,given_rest,given_rest]
  congr 2
  fin_cases i
  · exact G.pair_symmetric sym (by decide : (1:Fin 3)≠2) (by decide : (0:Fin 3)≠1)
  · exact G.pair_symmetric sym (by decide : (0:Fin 3)≠2) (by decide : (0:Fin 3)≠1)
  · rfl

theorem full_entropy (P : Law (Ω G)) : nats P=h1 G P+h2 G P+h3 G P := by
  rw [h3,given_rest,h1,h2,given]
  change _=_+(nats (push P (G.pair 0 1))-_)+(nats P-nats (push P (G.pair 0 1)))
  ring

end
end ColorfulKK.Triangle
