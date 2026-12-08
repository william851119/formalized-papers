import EntropyTuran.TreeKernel
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace EntropyTuran.Tree
open CliquePowers.Entropy Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (μ : Law (V×V))

/-- Every one-vertex marginal is the stationary law. The support consists of
graph homomorphisms, and the entropy adds one transition term per tree edge. -/
structure Sampling (Q : Law (W→V)) : Prop where
  vertex (j : W) : push Q (fun f=>f j)=push μ Prod.fst
  hom (f : W→V) : 0<Q.mass f → ∀j l,T.Adj j l→G.Adj (f j) (f l)
  entropy : nats Q=nats (push μ Prod.fst)+(Fintype.card W-1:ℕ)*given μ Prod.snd Prod.fst

def extend (a : W) (pair : (({a}ᶜ : Set W)→V)×V) (v : W) : V :=
  if h : v=a then pair.2 else pair.1 ⟨v,h⟩

omit [Fintype V] [Fintype W] in
private theorem extend_inj (a : W) : Function.Injective (extend (V:=V) a) := by
  intro x y eq
  apply Prod.ext
  · funext b; simpa [extend,(show b.val≠a from b.prop)] using congrFun eq b.val
  · simpa [extend] using congrFun eq a

theorem sample_leaf [DecidableRel T.Adj] (symm : push μ Prod.swap=μ)
    (edges : ∀z,0<μ.mass z→G.Adj z.1 z.2) (a : W) (parent : ({a}ᶜ : Set W))
    (unique : ∀v,T.Adj a v→v=parent.val)
    (Q : Law (({a}ᶜ : Set W)→V)) (sample : Sampling G (T.induce {a}ᶜ) μ Q) :
    ∃ R : Law (W→V), Sampling G T μ R := by
  let f (x : ({a}ᶜ : Set W)→V) := x parent
  let L := attach μ Q f
  let g (s : (({a}ᶜ : Set W)→V)×V) := (f s.1,s.2)
  have parentMarg : push Q f=push μ Prod.fst := sample.vertex parent
  have pair : push L g=μ := attach_pair μ Q f parentMarg
  have old : push L Prod.fst=Q := attach_old μ Q f
  refine ⟨push L (extend a),⟨?_,?_,?_⟩⟩
  · intro v
    rw [push_comp]
    by_cases hv : v=a
    · subst v
      have equal : (fun x : W→V=>x a) ∘ extend a=Prod.snd ∘ g := by funext s; simp [extend,g]
      rw [equal,←push_comp,pair,marginal_stationary μ symm]
    · let b : ({a}ᶜ : Set W) := ⟨v,hv⟩
      have equal : (fun x : W→V=>x v) ∘ extend a=(fun w : ({a}ᶜ : Set W)→V=>w b) ∘ Prod.fst := by
        funext s; simp [extend,hv,b]
      rw [equal,←push_comp,old,sample.vertex b]
  · intro x hx
    obtain ⟨s,rfl,live⟩ := (push_mass_pos_iff L (extend a) x).mp hx
    have valid := edges (g s) (pair ▸ push_mass_pos_of L g live)
    have inherited := sample.hom s.1 (old ▸ push_mass_pos_of L Prod.fst live)
    intro v w adj
    by_cases va : v=a
    · subst v
      have e := unique w adj
      subst w
      simpa [extend,(show parent.val≠a from parent.prop),f,g] using valid.symm
    by_cases wa : w=a
    · subst w
      have e := unique v adj.symm
      subst v
      simpa [extend,(show parent.val≠a from parent.prop),f,g] using valid
    · simpa [extend,va,wa] using inherited ⟨v,va⟩ ⟨w,wa⟩ adj
  · rw [nats_push_inj L _ (extend_inj a),attach_entropy μ Q f parentMarg,sample.entropy]
    have smaller : Fintype.card ({a}ᶜ : Set W)=Fintype.card W-1 := by
      rw [Fintype.card_compl_set,Set.card_singleton]
    have alive : 0<Fintype.card ({a}ᶜ : Set W) := Fintype.card_pos_iff.mpr ⟨parent⟩
    have count : Fintype.card W-1=(Fintype.card ({a}ᶜ : Set W)-1)+1 := by omega
    rw [count,Nat.cast_add_one]; ring

end
end EntropyTuran.Tree
