import ColorfulKK.FieldFourSets
import ColorfulKK.FourFibers
import ColorfulKK.LexTriangles

namespace ColorfulKK.FieldPlane
open Finset CliquePowers
open scoped Classical
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

/-- For every ordered rainbow triangle, the allowed choices in its affine
coordinate system are in bijection with the actual fourth vertices. -/
def fourthChoices (a b c : Pt K) (rain : (graph K).Rainbow a b c) :
    {p : Pt K // Allowed p} ≃ {z : Pt K // Legal ![a,b,c,z]} where
  toFun p := ⟨frame a b c p.val,(legal_fourth a b c (independent_of_rainbow K rain) p.val).mpr p.prop⟩
  invFun z := ⟨(frameEquiv a b c (independent_of_rainbow K rain)).symm z.val,by
    let e := frameEquiv a b c (independent_of_rainbow K rain)
    apply (legal_fourth a b c (independent_of_rainbow K rain) (e.symm z.val)).mp
    change Legal ![a,b,c,e (e.symm z.val)]
    rw [e.apply_symm_apply]; exact z.prop⟩
  left_inv p := Subtype.ext ((frameEquiv a b c _).symm_apply_apply p.val)
  right_inv z := Subtype.ext ((frameEquiv a b c _).apply_symm_apply z.val)

omit [Field K] [Fintype K] in
private theorem tuple_eta (x : Fin 4→Pt K) : ![x 0,x 1,x 2,x 3]=x := by funext i; fin_cases i <;> rfl

private def splitFour : {x : Fin 4→Pt K // Legal x} ≃
    (Σ t : Graph.Tri (graph K),{z : Pt K // Legal ![t.val.1,t.val.2.1,t.val.2.2,z]}) where
  toFun x := ⟨⟨(x.val 0,x.val 1,x.val 2),base_rainbow K x.prop⟩,⟨x.val 3,by rw [tuple_eta]; exact x.prop⟩⟩
  invFun s := ⟨![s.1.val.1,s.1.val.2.1,s.1.val.2.2,s.2.val],s.2.prop⟩
  left_inv x := Subtype.ext (tuple_eta K x.val)
  right_inv _ := rfl

theorem fourth_count :
    24*(rainbowFour K).card=6*((graph K).cliques 3).card*Fintype.card {p : Pt K // Allowed p} := by
  have eq := Fintype.card_congr ((fourTuple K).trans (splitFour K))
  have uniform : Uniform (rainbowFour K) 4 := fun S h=>((graph K).mem_rainbowCliques.mp h).1
  change Fintype.card (Ordered (rainbowFour K) 4)=_ at eq
  rw [Ordered.card uniform,Fintype.card_sigma] at eq
  have fiber (t : Graph.Tri (graph K)) : Fintype.card {z : Pt K // Legal ![t.val.1,t.val.2.1,t.val.2.2,z]}=
      Fintype.card {p : Pt K // Allowed p} := (Fintype.card_congr (fourthChoices K _ _ _ t.prop)).symm
  have triangles : Fintype.card (Graph.Tri (graph K))=6*((graph K).cliques 3).card :=
    (Fintype.card_congr (graph K).rainbowEquiv).symm.trans (Ordered.card ((graph K).cliques_uniform 3))
  simpa only [fiber,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,triangles,show Nat.factorial 4=24 by decide] using eq

theorem minus_one_eq_iff : (-1:K)=1 ↔ Fintype.card K%2=0 := by
  rw [←FiniteField.even_card_iff_char_two]
  constructor
  · intro eq
    exact (by_contra fun ne=>Ring.neg_one_ne_one_of_char_ne_two ne eq)
  · intro eq
    have z := ringChar.Nat.cast_ringChar (R:=K)
    rw [eq] at z
    have two : (2:K)=0 := by simpa using z
    linear_combination -two

theorem rainbow_four_counts : let q := Fintype.card K
    2*((graph K).cliques 2).card=q^2*(q^2-1) ∧
    24*((graph K).rainbowCliques 4).card=q^2*(q^2-1)*q*(q-1)*
      (if q%2=0 then (q-2)*(q-4) else (q-3)^2) := by
  dsimp only
  have m := (planeColoring K).edge_triangle_counts
  simp only [Nat.add_sub_cancel,show Fintype.card K+1-2=Fintype.card K-1 by omega] at m
  refine ⟨m.1,?_⟩
  change 24*(rainbowFour K).card=_
  rw [fourth_count,allowed_count,minus_one_eq_iff]
  rw [m.2]
  split <;> ring

end
end ColorfulKK.FieldPlane
