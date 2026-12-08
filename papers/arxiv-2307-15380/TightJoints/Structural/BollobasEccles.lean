import TightJoints.SetTheory.Hyperplanes
import TightJoints.SetTheory.Transverse
import TightJoints.SetTheory.Questions
import TightJoints.Structural.PlaneRecognition

namespace TightJoints.Structural.BollobasEccles
open Finset Polynomial KKEntropy.Joints TightJoints.SetTheory.Projected
open scoped Classical
noncomputable section
abbrev V := Fin 6
def mate : V→V := ![1,0,3,2,5,4]
def dom (i : V) := univ.erase i
def core (i : V) := (dom i).erase (mate i)
def lineLabel (i v : V) := (dom i).erase v
def hyperLabel (i v : V) : Finset V := {mate i,v}
def lineLabels : Finset (Finset V) := univ.biUnion (fun i => (core i).image (lineLabel i))

private theorem sizes : lineLabels.card=12 ∧ ∀i,(dom i).card=5 ∧ (core i).card=4 := by decide
private def order (i : V) : Fin 4 ≃ core i :=
  (Fintype.equivFinOfCardEq (show Fintype.card ↥(core i)=4 by rw [Fintype.card_coe,(sizes.2 i).2])).symm
private def t : V ↪ ℝ := Fin.valEmbedding.trans (Infinite.natEmbedding ℝ)
private def N : Nodes t 4 := by
  let U := KKEntropy.Questions.evaluationNodes t 4
  refine ⟨⟨U.node,U.injective⟩,U.avoid,?_⟩
  exact U.separates
private def lineIdx (i : V) (j : Fin 4) : ↥lineLabels :=
  ⟨lineLabel i (order i j),mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (order i j).property⟩⟩

def configuration : Configuration ℝ V ↥lineLabels 4 where
  point := fun i j => (vertex t (dom i)).eval (N.node j)
  distinct := fun i j eq => by
    have dd := N.separates 0 (congrFun eq 0)
    exact (univ : Finset V).erase_injOn (mem_univ i) (mem_univ j) dd
  base := fun E j => N.node j*(vertex t E.val).eval (N.node j)
  direction := fun E j => (vertex t E.val).eval (N.node j)
  pick := lineIdx
  independent := fun i => projected_independent N (dom i) (core i) (erase_subset ..) (order i)
  incident := fun i j => by
    refine ⟨-t (order i j).val,?_⟩
    funext s
    have vd := erase_subset _ _ (order i j).property
    have factor : vertex t (dom i)=(Polynomial.X-Polynomial.C (t (order i j).val))*vertex t (lineIdx i j).val := by
      rw [mul_comm]; exact (prod_erase_mul (dom i) _ vd).symm
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,factor,eval_mul,eval_sub,eval_X,eval_C]
    ring

private def plane (E : Finset V) : Set (Fin 4→ℝ) := vertexFlat (r:=5) N E

private theorem identifies (i : V) (j : Fin 4) :
    planeAt configuration i j=plane (hyperLabel i (order i j)) := by
  let v := (order i j).val
  let E := hyperLabel i v
  have pairs : ∀ i v:V,v∈core i → (hyperLabel i v).card=2 ∧ hyperLabel i v⊆dom i := by decide
  obtain ⟨sz,sub⟩ := pairs i v (order i j).property
  apply recognizes_plane configuration i j (vertexFlat (r:=5) N E)
  · exact point_mem_flat N (sizes.2 i).1 sub
  · rw [flat_dimension N E (by decide) (by change 5-(hyperLabel i v).card≤4; rw [sz]; decide),show E.card=2 from sz]
    decide
  · intro l ne
    have other : (order i l).val≠v := fun h => ne ((order i).injective (Subtype.ext h))
    apply deletion_mem_direction N (sizes.2 i).1 sub
    obtain ⟨nm,inD⟩ := mem_erase.mp (order i l).property
    exact mem_sdiff.mpr ⟨inD,by simpa [E,hyperLabel] using And.intro nm other⟩

private def tags (i w : V) := ((core i).erase w).image (hyperLabel i)

private theorem local_tags (i : V) (j : Fin 4) :
    linePlanes configuration i j=(tags i (order i j)).image plane := by
  have domain : (univ.erase j).image (fun h => (order i h).val)=(core i).erase (order i j).val := by
    ext v
    constructor
    · rintro hv
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
      exact mem_erase.mpr ⟨fun eq => (mem_erase.mp hl).1 ((order i).injective (Subtype.ext eq)),(order i l).property⟩
    · rintro hv
      obtain ⟨diff,inside⟩ := mem_erase.mp hv
      obtain ⟨l,eq⟩ := (order i).surjective ⟨v,inside⟩
      exact mem_image.mpr ⟨l,mem_erase.mpr ⟨fun h => diff (h ▸ congrArg Subtype.val eq.symm),mem_univ _⟩,
        congrArg Subtype.val eq⟩
  rw [linePlanes,tags,←domain,image_image,image_image]
  exact image_congr fun l _ => identifies i l

/-- At the ends of any one of the twelve lines, the two three-element
families of local hyperplanes have precisely one member in common. -/
theorem single_shared_plane {i j : V} (ne : i≠j) {a b : Fin 4}
    (same : configuration.pick i a=configuration.pick j b) :
    (linePlanes configuration i a∩linePlanes configuration j b).card=1 := by
  let u := (order i a).val
  let v := (order j b).val
  have common : lineLabel i u=lineLabel j v := congrArg Subtype.val same
  have finiteCheck : ∀i j u v : V,i≠j → u∈core i → v∈core j → lineLabel i u=lineLabel j v →
      (tags i u∩tags j v).card=1 := by decide
  have two : ∀i w : V,∀E∈tags i w,E.card=2 := by decide
  have inj : Set.InjOn plane ((tags i u∪tags j v : Finset (Finset V)) : Set (Finset V)) := by
    have size (E : Finset V) (inU : E∈tags i u∪tags j v) : E.card=2 :=
      (mem_union.mp inU).elim (two i u E) (two j v E)
    intro E he F hf eq
    apply flat_injective N ((size E he).trans (size F hf).symm) (r:=5)
    · rw [size E he]; decide
    · exact SetLike.coe_injective eq
  rw [local_tags,local_tags,←image_inter_of_injOn _ _ (by simpa only [coe_union] using inj),card_image_of_injOn (inj.mono
    (show tags i u∩tags j v⊆tags i u∪tags j v from inter_subset_left.trans subset_union_left))]
  exact finiteCheck i j u v ne (order i a).property (order j b).property common

private theorem label_size (l : ↥lineLabels) : l.val.card=4 :=
  (by decide : ∀E∈lineLabels,E.card=4) _ l.property

private theorem geometric_line (l : ↥lineLabels) :
    lineSet configuration l=(vertexFlat (r:=5) N l.val : Set (Fin 4→ℝ)) := by
  ext x
  change (∃b : ℝ,(fun j => N.node j*(vertex t l.val).eval (N.node j))+b •
    (fun j => (vertex t l.val).eval (N.node j))=x) ↔ x∈vertexFlat (r:=5) N l.val
  rw [mem_flat_iff,label_size]
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨Polynomial.X+Polynomial.C b,Polynomial.monic_X_add_C _,by simp,fun i => ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    ring
  · rintro ⟨p,pm,ps,val⟩
    have eq := pm.eq_X_add_C (show p.natDegree=1 from ps)
    refine ⟨p.coeff 0,funext fun i => ?_⟩
    rw [val i]
    conv_rhs => rw [eq]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    ring

theorem distinct_lines : Function.Injective (lineSet configuration) := by
  intro l m eq
  simp only [geometric_line] at eq
  exact Subtype.ext (flat_injective N ((label_size l).trans (label_size m).symm)
    (by rw [label_size l]; decide : 5-l.val.card<4) (SetLike.coe_injective eq))

theorem exact_incidence (i : V) (l : ↥lineLabels) : configuration.point i∈lineSet configuration l ↔ l.val⊆dom i := by
  rw [geometric_line]
  constructor
  · intro h
    obtain ⟨q,qm,qs,eq⟩ := (mem_flat_iff N l.val _).mp h
    let S := dom i∩l.val
    have a : S⊆dom i := inter_subset_left
    have b : S⊆l.val := inter_subset_right
    have qdeg : q.natDegree=1 := by simpa [label_size] using qs
    have bounds : ∀i (E:Finset V), E∈lineLabels →
      ((dom i)\((dom i)∩E)).card≤2 ∧ (E\((dom i)∩E)).card≤1 := by decide
    obtain ⟨ac,bc⟩ := bounds i l.val l.property
    have poly : vertex t (dom i\S)=vertex t (l.val\S)*q := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ N.node.injective
      · intro j
        have loc := eq j
        change (vertex t (dom i)).eval _=(vertex t l.val).eval _*q.eval _ at loc
        rw [point_factor a,point_factor b,eval_mul,eval_mul,mul_assoc] at loc
        rw [eval_mul]
        apply mul_left_cancel₀ (a:=(vertex t S).eval (N.node j)) _ loc
        simp only [vertex,eval_prod,eval_sub,eval_X,eval_C,ne_eq,prod_eq_zero_iff,sub_eq_zero]
        exact fun ⟨x,_,bad⟩ => N.avoid j x bad
      · rw [natDegree_mul (monic_vertex ..).ne_zero qm.ne_zero,degree_vertex,degree_vertex,qdeg,Fintype.card_fin]
        dsimp only [S]; omega
    intro v hv
    by_contra miss
    have ns : v∉S := fun x => miss (a x)
    have van := (zero_vertex t (l.val\S) v).mpr (mem_sdiff.mpr ⟨hv,ns⟩)
    have localZero : (vertex t (dom i\S)).eval (t v)=0 := by rw [poly,eval_mul,van,zero_mul]
    exact miss (mem_sdiff.mp ((zero_vertex ..).mp localZero)).1
  · exact point_mem_flat N (sizes.2 i).1

end
end TightJoints.Structural.BollobasEccles
