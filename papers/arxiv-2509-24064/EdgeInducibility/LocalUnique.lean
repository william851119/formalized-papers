import EdgeInducibility.LocalCirculation

namespace EdgeInducibility.LocalGraph
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : LocalGraph V}

private theorem row_deficient {w : (V×Bool)→(V×Bool)→ℝ} (hw : FractionalPerfect G.matched w)
    (x : V×Bool) : w x (mate x)<1 ↔ ∃ y, y≠mate x ∧ 0<w x y := by
  have row := sum_erase_add (s:=univ) (w x) (mem_univ (mate x))
  rw [hw.2] at row
  have pos : 0 < ∑ y∈univ.erase (mate x),w x y ↔ ∃y, y≠mate x ∧ 0<w x y := by
    rw [sum_pos_iff_of_nonneg (fun i _=>hw.1.nonneg x i)]
    simp
  constructor <;> intro h
  · exact pos.mp (by linarith)
  · have := pos.mpr h
    linarith

/-- In a topologically ordered local graph, the first pair whose matching edge
is deficient would have positive external weights at both its signs. -/
theorem unique_of_acyclic (acyclic : G.Acyclic) : G.VerticalUnique := by
  obtain ⟨order⟩ := proposition4_8 acyclic
  intro w hw
  let bad := univ.filter fun v=>w (v,false) (v,true)<1
  have deficient (x : V×Bool) : x.1∈bad ↔ w x (mate x)<1 := by
    rcases x with ⟨v,i⟩
    cases i <;> simp [bad,mate,hw.1.symm (v,true) (v,false)]
  have none : ¬bad.Nonempty := by
    intro ne
    obtain ⟨v,hv,minimal⟩ := exists_min_image bad order.rank ne
    let x := (v,!(order.forward v))
    have hx : w x (mate x)<1 := (deficient x).mp hv
    obtain ⟨y,apart,positive⟩ := (row_deficient hw x).mp hx
    have hy : y.1∈bad := (deficient y).mpr ((row_deficient hw y).mpr ⟨x,by
      intro h; apply apart; simp [h],by rwa [hw.1.symm]⟩)
    have edge : G.matched.Adj x y := by
      by_contra h
      rw [hw.1.supported _ _ h] at positive
      exact (lt_irrefl _ positive)
    have support : 0<G.mult x y := edge.resolve_left (fun h=>apart ((mate_eq_iff _ _).mpr h))
    have diff : x.1≠y.1 := by
      have h : 0<G.mult (x.1,x.2) (y.1,y.2) := support
      intro eq
      rw [eq,G.loopless] at h
      omega
    have lt : order.rank v<order.rank y.1 :=
      lt_of_le_of_ne (minimal _ hy) (fun h=>diff (order.rank.injective h))
    have impossible := order.signs v y.1 x.2 y.2 lt support
    change (!(order.forward v))=order.forward v at impossible
    cases order.forward v <;> simp_all
  have one (x : V×Bool) : w x (mate x)=1 := by
    have h := single_le_sum (f:=w x) (fun i _=>hw.1.nonneg x i) (mem_univ (mate x))
    rw [hw.2] at h
    exact h.antisymm (le_of_not_gt (fun lt=>none ⟨x.1,(deficient x).mpr lt⟩))
  funext x y
  by_cases h : y=mate x
  · simp [verticalWeight,h,one]
  · rw [verticalWeight,if_neg h]
    apply le_antisymm _ (hw.1.nonneg _ _)
    apply le_of_not_gt
    intro hpos
    have lt := (row_deficient hw x).mpr ⟨y,h,hpos⟩
    rw [one] at lt
    exact lt_irrefl _ lt

/-- Proposition 4.9. Contracting a perfect matching gives an LDAG exactly when
the matching weights are the unique fractional perfect matching. -/
theorem proposition4_9 (G : LocalGraph V) : G.VerticalUnique ↔ G.Acyclic :=
  ⟨fun h cycle=>not_unique_of_closed cycle h,unique_of_acyclic⟩
end
end EdgeInducibility.LocalGraph
