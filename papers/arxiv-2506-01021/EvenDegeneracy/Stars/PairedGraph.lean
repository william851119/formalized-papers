import EvenDegeneracy.Stars.RelabelFailure

namespace EvenDegeneracy.Stars
open Finset Random CliquePowers.Entropy Filter Real
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {B C A : Finset V} {s t N M : ℕ}
variable (D : Side (↥B) s N) (E : Side (↥C) t M)

def remainingGraphs (G : SimpleGraph V) :=
  ((G.induce (B:Set V)).induce (D.kept:Set (↥B)),(G.induce (C:Set V)).induce (E.kept:Set (↥C)))

theorem remainingGraphs_decode (x : Pair V→Bit) : remainingGraphs D E (decode x)=graphPair D E x := by
  have h (S : Finset V) : (decode x).induce (S:Set V)=decode (sideBits S x) :=
    (decodeInside_eq S x).symm
  unfold remainingGraphs graphPair Side.graphOutput Side.residualGraph
  rw [decodeInside_eq,decodeInside_eq,h B,h C]

theorem initial_to_fixed {Z : Type*} (Γ : SimpleGraph V→Z) (d : Disjoint B C)
    (ab : Disjoint A B) (ac : Disjoint A C) (η : ℕ) (G : SimpleGraph V) {p : ℝ}
    (hp : 0<p) (hq : p<1)
    (atom : ∀H, Γ H=Γ G ↔ fixedInfo D E η (encode H)=fixedInfo D E η (encode G)) :
    let P := graphLaw V p hp.le hq.le
    let Q := atValue P (revealed A) G (graphLaw_positive hp hq G)
    push (atValue Q Γ G (atValue_live P (revealed A) G (graphLaw_positive hp hq G))) (remainingGraphs D E)=
      push (atValue (edgeLaw V p hp hq) (fixedInfo D E η) (encode G) (edgeLaw_positive p hp hq _)) (graphPair D E) := by
  let P := graphLaw V p hp.le hq.le
  let R := edgeLaw V p hp hq
  let f := fun H=>(revealed A H,Γ H)
  let x := encode G
  let z := edgeLaw_positive p hp hq x
  have xG : decode x=G := (edgeCoordinates V).right_inv G
  have xI (o : Pair V→Bit) : encode (decode o)=o := (edgeCoordinates V).left_inv o
  have equivalence := atValue_congr R (f:=f ∘ decode) (g:=fixedInfo D E η) x z (by
    intro o
    simp only [f,Function.comp_apply,xG,Prod.mk.injEq,atom,xI]
    refine and_iff_right_of_imp (fun h=>?_ )
    rw [←xG]
    exact initial_revelation_determined D E d ab ac η h)
  have transfer := atValue_push R decode f x z
  have eval (P₁ : Law (SimpleGraph V)) (i : SimpleGraph V) (l : 0<P₁.mass i)
      (hP : P₁=P) (hG : i=G) : atValue P₁ f i l=atValue P f G (graphLaw_positive hp hq G) := by
    subst P₁; subst i; rfl
  have lift : push (atValue R (fixedInfo D E η) x z) decode=atValue P f G (graphLaw_positive hp hq G) := by
    rw [←equivalence,transfer]
    exact eval _ _ _ rfl xG
  dsimp only
  rw [atValue_pair]
  change push (atValue P f G _) _=_
  rw [←lift,push_comp]
  exact congrArg (push _) (funext (remainingGraphs_decode D E))

omit [Fintype V] in
theorem comparison_failure_le (η : ℕ) {p α : ℝ} (hp : 0<p) (hq : p<1) (x : Pair B→Bit)
    (admissible : ((D.exposed η).card:ℝ)≤(D.kept.card:ℝ)^(1-2*α)) :
    prob (D.comparison η hp hq x) (fun H=>¬EvenDegenerate H)≤failure α p hp.le hq.le D.kept.card := by
  have size : (verticesOf D.kept (D.exposed η)).card=(D.exposed η).card := by
    apply card_bij' (fun a _=>a.val)
      (fun a ha=>(⟨a,(mem_inter.mp ha).1⟩ : D.kept)) <;> simp_all [verticesOf,Side.exposed]
  unfold Side.comparison Side.graphRevelation
  have h := partiallyRevealed_failure_le hp hq (verticesOf D.kept (D.exposed η))
    (by simpa only [Fintype.card_coe,size] using admissible) (D.graphOutput x)
    ((D.graphOutput_positive hp hq x).trans_le (mass_le_prob _ _ rfl))
  convert h using 1 <;> congr!
  simp

/-- The fixed-record comparison applied to a partially revealed input graph
and two literal induced remnants on a successful fiber. -/
theorem proposition5_5_on_fiber {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∀ᶠ η : ℕ in atTop, ∀ (W : Type*) [Fintype W] [LinearOrder W] (A B C : Finset W)
      (_ : Disjoint B C) (_ : Disjoint A B) (_ : Disjoint A C) {s t N M : ℕ}
      (D : Side (↥B) s N) (E : Side (↥C) t M),
      s≤N → t≤M → 2*η≤N → 2*η≤M → η≤(D.rightOutside η).card → η≤(E.rightOutside η).card →
      (Fintype.card W:ℝ)≤exp ((η:ℝ)*(pStar p)^2/10) → ∀ {Z : Type*} (Γ : SimpleGraph W→Z) (G : SimpleGraph W),
      (∀H, Γ H=Γ G ↔ fixedInfo D E η (encode H)=fixedInfo D E η (encode G)) →
      let P := graphLaw W p hp.le hq.le
      let Q := atValue P (revealed A) G (graphLaw_positive hp hq G)
      Close (8*exp (-(η:ℝ)*(pStar p)^2/30))
        (push (atValue Q Γ G (atValue_live P (revealed A) G (graphLaw_positive hp hq G))) (remainingGraphs D E))
        (independentPair (D.comparison η hp hq (sideBits B (encode G)))
          (E.comparison η hp hq (sideBits C (encode G)))) := by
  filter_upwards [proposition5_5_fixed hp hq] with η bound W _ _ A B C d ab ac s t N M D E
    sn tm bn cm bw cw cap Z Γ G atom
  dsimp only
  have close := bound W B C d D E sn tm bn cm bw cw cap (encode G)
  exact (initial_to_fixed D E Γ d ab ac η G hp hq atom).symm ▸ close

end
end EvenDegeneracy.Stars
