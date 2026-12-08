import EvenDegeneracy.Stars.PairedCoordinates

namespace EvenDegeneracy.Stars
open Finset Random CliquePowers.Entropy Filter Real
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {B C : Finset V} {s t N M : ℕ}
variable (D : Side (↥B) s N) (E : Side (↥C) t M)

def fixedInfo (η : ℕ) (x : Pair V→Bit) :=
  (outside (interior B C) x, (D.rawInfo η (sideBits B x),E.rawInfo η (sideBits C x)))

def graphPair (x : Pair V→Bit) := (D.graphOutput (sideBits B x),E.graphOutput (sideBits C x))

private theorem transport_value {Ω Z : Type*} [Fintype Ω] {P Q : Law Ω} (eq : P=Q)
    (f : Ω→Z) (x : Ω) (h : 0<P.mass x) (g : 0<Q.mass x) : atValue P f x h=atValue Q f x g := by
  subst Q; rfl

private theorem condition_product {X Y A J : Type*} [Fintype X] [Fintype Y] (P : Law X) (Q : Law Y)
    (f : X→A) (g : Y→J) (x : X) (y : Y) (hp : 0<P.mass x) (hq : 0<Q.mass y) :
    atValue (independentPair P Q) (Prod.map f g) (x,y) (mul_pos hp hq)=
      independentPair (atValue P f x hp) (atValue Q g y hq) := by
  simpa only [atValue,Prod.map,Prod.mk.injEq] using
    product_after_records P Q (fun a=>f a=f x) (fun b=>g b=g y)
      (hp.trans_le (mass_le_prob _ _ rfl)) (hq.trans_le (mass_le_prob _ _ rfl))

/-- The exterior record and the two separate side records give the product of
the two single-side conditional laws, exactly. -/
theorem paired_after_records (d : Disjoint B C) (η : ℕ) {p : ℝ} (hp : 0<p) (hq : p<1)
    (x : Pair V→Bit) :
    push (atValue (edgeLaw V p hp hq) (fixedInfo D E η) x (edgeLaw_positive p hp hq x))
      (graphPair D E)=
      independentPair
        (push (D.selected p hp hq (D.rawInfo η) (sideBits B x)) (decodeInside D.kept))
        (push (E.selected p hp hq (E.rawInfo η) (sideBits C x)) (decodeInside E.kept)) := by
  let P := edgeLaw V p hp hq
  let L := edgeLaw B p hp hq
  let R := edgeLaw C p hp hq
  let F := outside (interior B C)
  let k := pairedBits B C
  let f := Prod.map (D.rawInfo η) (E.rawInfo η)
  let h := Prod.map D.graphOutput E.graphOutput
  let xB := sideBits B x
  let xC := sideBits C x
  have a := edgeLaw_positive p hp hq xB
  have b := edgeLaw_positive p hp hq xC
  let pos := edgeLaw_positive p hp hq x
  let Q := atValue P F x pos
  have both : push Q k=independentPair L R := after_exterior d hp hq x
  change push (atValue P (fun o=>(F o,(f ∘ k) o)) x pos) (h ∘ k)=_
  rw [←atValue_pair,←push_comp,atValue_push]
  have live : 0<(independentPair L R).mass (k x) := mul_pos a b
  have tr := transport_value both f (k x) (both.symm ▸ live) live
  rw [tr]
  change push (atValue (independentPair L R) f (xB,xC) _) h=_
  rw [condition_product,independent_map_pair]
  unfold Side.selected
  rw [push_comp,push_comp]
  rfl

namespace Side
variable {W : Type*} [Fintype W] [LinearOrder W] {k J : ℕ} (S : Side W k J)

def comparison (η : ℕ) {p : ℝ} (hp : 0<p) (hq : p<1) (x : Pair W→Bit) :=
  Random.partiallyRevealed p hp.le hq.le (verticesOf S.kept (S.exposed η))
    (S.graphRevelation η (S.graphOutput x))
    ((S.graphOutput_positive hp hq x).trans_le (mass_le_prob _ _ rfl))
end Side

/-- Proposition 5.5 for fixed exterior and two-side records. Both reference
laws are partially revealed graphs with the exact surviving revelations. -/
theorem proposition5_5_fixed {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∀ᶠ η : ℕ in atTop, ∀ (V : Type*) [Fintype V] [LinearOrder V] (B C : Finset V)
      (_ : Disjoint B C) {s t N M : ℕ} (D : Side (↥B) s N) (E : Side (↥C) t M),
      s≤N → t≤M → 2*η≤N → 2*η≤M → η≤(D.rightOutside η).card → η≤(E.rightOutside η).card →
      (Fintype.card V:ℝ)≤exp ((η:ℝ)*(pStar p)^2/10) → ∀ x : Pair V→Bit,
      Close (8*exp (-(η:ℝ)*(pStar p)^2/30))
        (push (atValue (edgeLaw V p hp hq) (fixedInfo D E η) x (edgeLaw_positive p hp hq x)) (graphPair D E))
        (independentPair (D.comparison η hp hq (sideBits B x)) (E.comparison η hp hq (sideBits C x))) := by
  let c := (pStar p)^2/30
  have hc : 0<c := div_pos (sq_pos_of_pos (Bipartite.pStar_pos hp hq)) (by norm_num)
  have limit : Tendsto (fun η : ℕ=>exp (-(c*(η:ℝ)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  filter_upwards [Side.lemma5_7_graph hp hq,limit.eventually_lt_const (by norm_num : (0:ℝ)<1/8)]
    with η single es V _ _ B C d s t N M D E bs ct bn cm bw cw cap x
  let ε := exp (-(η:ℝ)*(pStar p)^2/30)
  have small : ε<1/8 := by
    have eq : -(η:ℝ)*(pStar p)^2/30= -(c*(η:ℝ)) := by dsimp [c]; ring
    simpa only [ε,eq] using es
  have upper (A : Finset V) : (Fintype.card (↥A):ℝ)≤exp ((η:ℝ)*(pStar p)^2/10) := by
    refine le_trans ?_ cap
    exact_mod_cast (by simpa using A.card_le_univ : Fintype.card (↥A)≤Fintype.card V)
  rw [paired_after_records D E d]
  change Close (8*ε) _ _
  rw [show 8*ε=4*ε+4*ε by ring]
  exact close_product (by positivity) (by positivity) (by linarith)
    (single _ D bs bn bw (upper B) _) (single _ E ct cm cw (upper C) _)

end
end EvenDegeneracy.Stars
