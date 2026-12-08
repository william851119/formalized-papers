import EdgeInducibility.SmallFamilies
import EdgeInducibility.CliqueDensity
import EdgeInducibility.PatternIso

namespace EdgeInducibility.TwoParts
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {L R : Type*} [Fintype L] [Fintype R]

theorem star_copies_exact {t : ℕ} (ht : 0<t) (m : ℕ) :
    copies (star t) (star m)=m.choose t := by
  apply le_antisymm
  · have h := copies_le_edgeExtremum (star t) (star m) (no_isolates false 1 t (by decide) ht)
    simpa [star_extremum ht,star,edges] using h
  · simpa [star] using copies_lower (L:=Fin 1) (R:=Fin m) false 1 t

omit [Fintype L] [Fintype R] in
private theorem part_sizes (c : Bool) {t : ℕ} (ht : 2≤t) (A : Finset L) (B : Finset R)
    (e : balanced c t ≃g graph c A B) : A.card=t ∧ B.card=t := by
  have size := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at size
  let x : Fin t := ⟨0,by omega⟩
  have deg := e.degree_eq (.inr x)
  change (graph c A B).degree (e (.inr x))=(graph c (Fin t) (Fin t)).degree (.inr x) at deg
  rw [degree_right] at deg
  cases ex : e (.inr x) with
  | inr a =>
    rw [ex,degree_right,Fintype.card_coe,Fintype.card_fin] at deg
    omega
  | inl a =>
    cases c with
    | false =>
      rw [ex,degree_left] at deg
      simp only [Bool.false_eq_true,ite_false,zero_add,Fintype.card_fin,Fintype.card_coe] at deg
      omega
    | true =>
      let y : Fin t := ⟨1,by omega⟩
      have ne : e (.inr x) ≠ e (.inr y) := fun h =>
        (show (0:ℕ)≠1 by decide) (congrArg Fin.val (Sum.inr.inj (e.injective h)))
      have notadj : ¬ (graph true A B).Adj (e (.inr x)) (e (.inr y)) := by rw [e.map_rel_iff]; exact id
      rw [ex] at ne notadj
      cases ey : e (.inr y) with
      | inr b => exact (notadj (ey ▸ True.intro)).elim
      | inl b =>
        rw [ey] at ne notadj
        exact (notadj ⟨rfl,fun h=>ne (congrArg Sum.inl h)⟩).elim

/-- The induced balanced copies use exactly t vertices in each of the host's two parts. -/
theorem balanced_copies_exact (c : Bool) {t : ℕ} (ht : 2≤t) :
    copies (balanced c t) (graph c L R)=(Fintype.card L).choose t*(Fintype.card R).choose t := by
  apply le_antisymm _ (copies_lower c t t)
  let target := ((univ : Finset L).powersetCard t) ×ˢ ((univ : Finset R).powersetCard t)
  have sizes (S : copySets (balanced c t) (graph c L R)) : S.val.toLeft.card=t ∧ S.val.toRight.card=t := by
    obtain ⟨e⟩ := (mem_copySets ..).mp S.prop
    have eq := S.val.toLeft_disjSum_toRight
    rw [←eq] at e
    exact part_sizes c ht _ _ (e.trans (subIso c _ _).symm)
  let f (S : copySets (balanced c t) (graph c L R)) : target :=
    ⟨(S.val.toLeft,S.val.toRight),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(sizes S).1⟩,
      mem_powersetCard.mpr ⟨subset_univ _,(sizes S).2⟩⟩⟩
  have inj : Function.Injective f := by
    intro x y eq
    have l := congrArg Prod.fst (congrArg Subtype.val eq)
    have r := congrArg Prod.snd (congrArg Subtype.val eq)
    exact Subtype.ext (x.val.toLeft_disjSum_toRight.symm.trans ((congrArg₂ disjSum l r).trans y.val.toLeft_disjSum_toRight))
  simpa only [copies,Fintype.card_coe,target,card_product,card_powersetCard,card_univ] using Fintype.card_le_of_injective f inj

private def singleEdgeIso (c : Bool) : balanced c 1 ≃g completeGraph (Fin 2) where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    rintro (a|a) (b|b) <;> change finSumFinEquiv _≠finSumFinEquiv _ ↔ _
    all_goals rw [finSumFinEquiv.injective.ne_iff]
    all_goals simp [balanced,graph,Subsingleton.elim a b]

theorem single_edge_density (c : Bool) : edgeInducibility (balanced c 1)=1 :=
  (edgeInducibility_iso (singleEdgeIso c)).trans (clique_density (by decide))

/-- Equal-sized growing host parts already attain the balanced biclique entry of Table 1. -/
theorem balanced_biclique_limit {t : ℕ} (ht : 2≤t) :
    Filter.Tendsto (fun n : ℕ => (labelled (balanced false t) (balanced false n):ℝ) /
      (2*((balanced false n).edgeFinset.card:ℝ))^t) Filter.atTop (nhds (2/(2:ℝ)^t)) := by
  haveI : Nonempty (Fin t) := ⟨⟨0,by omega⟩⟩
  have a := aut_balanced (L:=Fin t)
  simp only [Fintype.card_fin] at a
  let coeff := (2*(t.factorial:ℝ)^2)/(2:ℝ)^t
  have h := (choose_ratio_limit t).pow 2
  have pos : (t.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
  convert h.const_mul coeff using 1
  · funext n
    rw [labelled_eq,balanced_copies_exact false ht,a]
    simp only [balanced,edges,Fintype.card_fin,Bool.false_eq_true,ite_false,add_zero,Nat.cast_mul,Nat.cast_ofNat]
    dsimp only [coeff]
    rw [mul_pow,mul_pow]
    ring
  · dsimp only [coeff]
    field_simp

end
end EdgeInducibility.TwoParts
