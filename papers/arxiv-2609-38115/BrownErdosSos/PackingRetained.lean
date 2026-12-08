import BrownErdosSos.PackingFactorModel

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {V : Type*} [Fintype V] {r t k n : ℕ} {S : Seed V r t}

theorem pruned_of_retained (fit : t≤r) (ht : 0<t) (hk : 2≤k)
    (strict : StrictFree S.E (r-t) t k) (girth : GirthAbove S (k/2))
    (blue : Graph (Fin n)) (E : Family V (Fin n)) (ok : ∀f∈E,Admissible S blue f)
    (D T C : ℕ) (δ : ℝ) (R : Family V (Fin n)) (sub : R⊆E)
    (plenty : (1-δ)*(n.choose t:ℝ)*D ≤
      ((Thin.retained (costs S k (k*(4*T+9)) C D blue E) D R).card:ℝ)*S.J.card) :
    Nonempty (Pruned S k n D T C δ) := by
  classical
  letI : DecidableEq (V↪Fin n) := Classical.decEq _
  let G := costs S k (k*(4*T+9)) C D blue E
  let A := Thin.retained G D R
  let H := factorModel S k blue A
  have ae : A⊆E := sdiff_subset.trans sub
  have adm : ∀f∈A,Admissible S blue f := fun f h=>ok f (ae h)
  have spread (P : Family V (Fin n)) (pa : P⊆A) (small : P.card≤k*(4*T+9)) : Spread t P := by
    intro Q qp ne
    by_contra! dense
    have size : Q.card∈G.sizes := mem_Icc.mpr ⟨card_pos.mpr ne,(card_le_card qp).trans small⟩
    have member : Q∈G.hazards Q.card := mem_filter.mpr ⟨mem_powerset.mpr ((qp.trans pa).trans ae),rfl,dense⟩
    exact Thin.retained_safe G D R size member ne (qp.trans pa)
  have bounds : Nibble.DegreeBounds H S.J.card k C D := by
    apply factor_degrees ae fit hk
    · intro p hp
      have eq : rootScope S A p=G.scope p∩A := by
        ext f; simp only [rootScope,mem_filter,mem_inter,G,costs]
        constructor
        · exact fun h=>⟨⟨ae h.1,h.2⟩,h.1⟩
        · exact fun h=>⟨h.2,h.1.2⟩
      rw [eq]
      exact Thin.retained_resource G D R hp
    · intro f hf j lo hi
      exact Thin.retained_degree G D R (mem_Icc.mpr ⟨lo,hi⟩) hf
  refine ⟨⟨H,bounds,H.separated_of_girth bounds.supported ?_,plenty,?_⟩⟩
  · unfold Nibble.Factors.NoShortCycle
    change ∀v (p : (factorModel S k blue A).incidence.Walk v v),p.IsCycle→4*T+8<p.length
    rw [factor_incidence adm]
    exact no_short_cycle fit ht hk strict adm (4*T+8) spread
  · intro B legal
    apply factor_transfer adm fit ht hk strict girth _ legal
    intro Q qa two dense
    have pos : Q.Nonempty := card_pos.mp (by omega)
    have bound : 2≤k*(4*T+9) := by
      calc 2 ≤ k := hk
           _ ≤ k*(4*T+9) := Nat.le_mul_of_pos_right k (by omega)
    exact (not_lt_of_ge (spread Q qa (two ▸ bound) Q Subset.rfl pos)) dense

end
end BrownErdosSos.Packing
