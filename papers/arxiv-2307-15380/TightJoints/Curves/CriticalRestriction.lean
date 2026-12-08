import TightJoints.Curves.CostBalance
import KKEntropy.Joints.PolytopeMean

namespace TightJoints.Curves.Configuration
open Finset KKEntropy.Joints
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ} (C : Configuration K P L d)

/-- Keep the selected curve directions at the remaining marked points. -/
def induced (S : Finset P) : Configuration K S L d where
  point p := C.point p
  distinct := C.distinct.comp Subtype.val_injective
  curve := C.curve
  pick p := C.pick p
  direction p := C.direction p
  regular p := C.regular p
  tangent p := C.tangent p
  independent p := C.independent p

omit [Fintype L] in
private theorem induced_card (S : Finset P) (T : Finset S) (l : L) :
    (((C.induced S).curvePoints l)∩T).card = ((C.curvePoints l)∩T.image Subtype.val).card := by
  classical
  have eq : (((C.induced S).curvePoints l)∩T).image Subtype.val=(C.curvePoints l)∩T.image Subtype.val := by
    ext p
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      obtain ⟨inL,inT⟩ := mem_inter.mp hq
      exact mem_inter.mpr ⟨(C.mem_curvePoints l q).mpr ((C.induced S).mem_curvePoints l q |>.mp inL),
        mem_image_of_mem _ inT⟩
    · intro h
      obtain ⟨inL,hq⟩ := mem_inter.mp h
      obtain ⟨q,inT,rfl⟩ := mem_image.mp hq
      refine mem_image.mpr ⟨q,mem_inter.mpr ⟨?_,inT⟩,rfl⟩
      exact ((C.induced S).mem_curvePoints l q).mpr ((C.mem_curvePoints l q).mp inL)
  rw [←eq,card_image_of_injective _ Subtype.val_injective]

theorem induced_cost (S : Finset P) (T : Finset S) :
    (C.induced S).totalCost T=C.totalCost (T.image Subtype.val) := by
  apply sum_congr rfl
  intro l _
  unfold Capped.fee
  congr 2
  convert C.induced_card S T l using 2
  congr 1
  congr 1
  exact Subsingleton.elim _ _

omit [Fintype P] in
theorem induced_cost_pos (S : Finset P) (ne : S.Nonempty) (hd : 0<d) :
    0 < ∑ l,(C.induced S).cost l := by
  obtain ⟨p,hp⟩ := ne
  let q : S := ⟨p,hp⟩
  let i : Fin d := ⟨0,hd⟩
  let l := C.pick q i
  have member : q ∈ (C.induced S).curvePoints l := ((C.induced S).mem_curvePoints l q).mpr ⟨i,rfl⟩
  have num := (show ((C.induced S).curvePoints l).Nonempty from ⟨q,member⟩).card_pos
  have pos : 0<(C.induced S).cost l := lt_min (C.curve l).positive num
  exact pos.trans_le (single_le_sum (fun j _ => Nat.zero_le ((C.induced S).cost j)) (mem_univ l))

/-- Choose a restriction of at least the original joint-to-degree ratio,
then equalize its positive weights by Lemma 5.7. -/
theorem balanced_restriction [Nonempty P] (hd : 0<d) :
    ∃ S : Finset P, S.Nonempty ∧
      0 < (∑ l,(C.induced S).cost l) ∧
      (Fintype.card P:ℝ)/(∑ l,(C.curve l).degree:ℕ) ≤ (S.card:ℝ)/(∑ l,(C.induced S).cost l:ℕ) ∧
      ∃ z : S → ℝ, (∀ p,0<z p) ∧ ∀ p,mean ((C.induced S).beta z p)=
        (∑ l,(C.induced S).cost l:ℕ)/(d*(Fintype.card S):ℝ) := by
  classical
  obtain ⟨S,ne,rate,best⟩ := Capped.minimum C.curvePoints (fun l => (C.curve l).degree)
  letI : Nonempty S := ne.to_subtype
  have full : (univ : Finset S).image Subtype.val=S := by ext p; simp
  have costS : (C.induced S).totalCost univ=C.totalCost S := by rw [C.induced_cost,full]
  have sumS : C.totalCost S = ((∑ l,(C.induced S).cost l:ℕ):ℝ) := by
    rw [←costS,(C.induced S).totalCost_univ,Nat.cast_sum]
  have crit (T : Finset S) (ok : T.Nonempty) (proper : T≠univ) :
      (C.induced S).totalCost univ/(Fintype.card S:ℝ)<(C.induced S).totalCost T/T.card := by
    let V := T.image Subtype.val
    have sub : V⊆S := by intro v hv; obtain ⟨q,_,rfl⟩ := mem_image.mp hv; exact q.property
    have size : V.card=T.card := card_image_of_injective _ Subtype.val_injective
    have small : V.card<S.card := by
      rw [size,←Fintype.card_coe S,←card_univ]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,proper⟩)
    have strict := best V (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun h => (ne_of_lt small) (congrArg card h)⟩)
      (ok.image Subtype.val)
    rw [costS,C.induced_cost,Fintype.card_coe,←size]
    exact strict
  obtain ⟨z,hz,h⟩ := (C.induced S).lemma5_7 crit
  have ep := C.induced_cost_pos S ne hd
  have bound : C.totalCost univ ≤ ((∑ l,(C.curve l).degree:ℕ):ℝ) := by
    rw [C.totalCost_univ,Nat.cast_sum]
    exact sum_le_sum fun l _ => Nat.cast_le.mpr (min_le_left ..)
  change C.totalCost S/S.card≤C.totalCost univ/(Fintype.card P:ℝ) at rate
  have pd : (0:ℝ)<Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have ps : (0:ℝ)<S.card := Nat.cast_pos.mpr ne.card_pos
  have ec : (0:ℝ)<(∑ l,(C.induced S).cost l:ℕ) := Nat.cast_pos.mpr ep
  have weight := (div_le_div_iff₀ ps pd).mp (rate.trans (div_le_div_of_nonneg_right bound pd.le))
  rw [sumS] at weight
  have positive : (0:ℝ)<(∑ l,(C.curve l).degree:ℕ) := by
    by_contra! bad
    exact (not_lt_of_ge weight) ((mul_nonpos_of_nonpos_of_nonneg bad ps.le).trans_lt (mul_pos ec pd))
  refine ⟨S,ne,ep,(div_le_div_iff₀ positive ec).mpr (by linarith only [weight]),z,hz,fun p => ?_⟩
  rw [mean,h p,costS,sumS,Fintype.card_coe,div_div]
  ring

end
end TightJoints.Curves.Configuration
