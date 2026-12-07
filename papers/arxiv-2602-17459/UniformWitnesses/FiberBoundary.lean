import UniformWitnesses.Modeling
import UniformWitnesses.Injection

namespace UniformWitnesses
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem mem_star_iff {x : V} {d : ℕ} {X : Finset V} :
    X∈star x d ↔ X.card=d+1 ∧ x∈X := by
  simp only [star,SmallVC.Polynomial.fullStar,mem_filter,SmallVC.Polynomial.mem_layer]

private def exceptionalW (x b c : V) (X : Finset V) : Finset V :=
  if X={x,b,c} then {b} else if h : ∃ i∈X, i≠x ∧ i≠b then {h.choose} else ∅

omit [Fintype V] in
private theorem exceptionalW_eq {x b c : V} (X : Finset V) :
    exceptionalW x b c X={b} ↔ X={x,b,c} := by
  by_cases he : X={x,b,c}
  · simp [exceptionalW,he]
  · rw [exceptionalW,if_neg he,iff_false_right he]
    split
    next h => exact fun eq => h.choose_spec.2.2 (singleton_inj.mp eq)
    next => simp

private theorem exceptionalWitness {x b c : V} (hb : x≠b)
    (X : Finset V) (hX : X∈star x 2) :
    Missing (star x 2) X (exceptionalW x b c X) ∧ (exceptionalW x b c X).card=1 := by
  have make (i : V) (hi : i∈X) (hne : i≠x) : Missing (star x 2) X {i} ∧ ({i}:Finset V).card=1 := by
    refine ⟨⟨singleton_subset_iff.mpr hi,?_⟩,card_singleton _⟩
    intro Y hY eq
    have bad := mem_inter.mpr ⟨(mem_star_iff.mp hX).2,(mem_star_iff.mp hY).2⟩
    exact hne (mem_singleton.mp (eq ▸ bad)).symm
  by_cases he : X={x,b,c}
  · rw [(exceptionalW_eq X).mpr he]
    exact make b (by simp [he]) hb.symm
  · have exists_i : ∃ i∈X,i≠x ∧ i≠b := by
      by_contra! bad
      have sub : X⊆{x,b} := by
        intro v hv
        by_cases eq : v=x
        · simp [eq]
        · simp [bad v hv eq]
      have h := card_le_card sub
      rw [(mem_star_iff.mp hX).1] at h
      simp [hb] at h
    rw [exceptionalW,if_neg he,dif_pos exists_i]
    exact make _ exists_i.choose_spec.1 exists_i.choose_spec.2.1

private def exceptionalModel {x b c : V} (hb : x≠b) (hc : x≠c) (hbc : b≠c) :
    Model (star x 2) (exceptionalW x b c) {b} 2 1 where
  cores := {{x,c}}
  small := by simp [hc]
  away := by simp [hb.symm,hbc]
  intersects := by simp
  covers := by
    intro X _ hw
    obtain rfl := (exceptionalW_eq X).mp hw
    simp
  hits := by
    intro X hX _ D hD
    rw [mem_singleton.mp hD]
    exact ⟨x,mem_inter.mpr ⟨by simp,(mem_star_iff.mp hX).2⟩⟩
  bounded := by rw [card_singleton]; decide

omit [Fintype V] in
private theorem witness_of_B1 {M : System V 2 1} {B : Finset V} (h : B∈M.B1) :
    B∈M.witnesses := (mem_filter.mp h).1

/-- In a full star of triples, every possible singleton model center is the star center.
The case of four or more vertices leaves a free third point to test the hitting property. -/
private theorem all_centers {M : System V 2 1} {x : V} (eqF : M.F=star x 2)
    (hn : 4≤Fintype.card V) (outside : ∀ X∈M.F,x∉M.W X)
    {B : Finset V} (hB : B∈M.B1) : M.center B=x := by
  classical
  have hmem := witness_of_B1 hB
  have bsize := M.witness_card hmem
  obtain ⟨b,he⟩ := card_eq_one.mp bsize
  have hxb : x≠b := by
    obtain ⟨X,hX,hW⟩ := mem_image.mp hmem
    intro e
    have h := outside X hX
    rw [hW,he] at h
    exact h (by simp [e])
  by_contra hne
  let y := M.center B
  have hyb : y≠b := by
    intro eq
    apply M.center_notMem hB
    change y∈B
    rw [eq]
    simp [he]
  have small : ({x,b,y}:Finset V).card < Fintype.card V := by
    have n₁ := card_insert_le x ({b,y}:Finset V)
    have n₂ := card_insert_le b ({y}:Finset V)
    simp only [card_singleton] at n₂
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<(univ\{x,b,y}).card by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  have zz := (mem_sdiff.mp hz).2
  simp only [mem_insert,mem_singleton,not_or] at zz
  let X : Finset V := {x,b,z}
  have hX : X∈M.F := by
    rw [eqF,mem_star_iff]
    simp [X,hxb,ne_comm.mp zz.1,ne_comm.mp zz.2.1]
  have hit := M.center_mem hB hX (by simp [he,X])
  change y∈({x,b,z}:Finset V) at hit
  exact (mem_insert.mp hit).elim hne fun h =>
    (mem_insert.mp h).elim hyb fun h' => zz.2.2 (mem_singleton.mp h').symm

/-- Claim 2.12's *whole-fiber* assertion fails for arbitrarily large full stars.
One assigned witness has its initial one-element model family unchanged by compression. -/
theorem claim2_12_boundary (n : ℕ) :
    ∃ (M : System (Fin (n+4)) 2 1) (x : Fin (n+4)), M.F=star x 2 ∧
      (∀ B∈M.B1,M.center B=x) ∧ (star x 2 \ M.F).card=0 ∧
      0 < ∑ B∈M.large.filter (x∉·),(M.members B).card := by
  classical
  let V := Fin (n+4)
  let x : V := ⟨0,by omega⟩
  let b : V := ⟨1,by omega⟩
  let c : V := ⟨2,by omega⟩
  have hb : x≠b := by intro eq; have := congrArg Fin.val eq; contradiction
  have hc : x≠c := by intro eq; have := congrArg Fin.val eq; contradiction
  have hbc : b≠c := by intro eq; have he := congrArg Fin.val eq; norm_num [b,c] at he
  let F := star x 2
  let W := exceptionalW x b c
  have un : Uniform F 3 := fun _ h => (mem_star_iff.mp h).1
  have hw := exceptionalWitness (c:=c) hb
  let model (B : Finset V) : Model F W B 2 1 :=
    if he : B={b} then he.symm ▸ exceptionalModel hb hc hbc
    else Classical.choice (lemma2_2 un hw B)
  let center (B : Finset V) := if h : ∃ y,{y}∈(model B).cores then h.choose else x
  let M : System V 2 1 := ⟨F,W,un,hw,model,center,fun B h => by simp [center,h,h.choose_spec]⟩
  let X : Finset V := {x,b,c}
  have hX : X∈M.F := mem_star_iff.mpr (by simp [X,hb,hc,hbc])
  have eq : M.W X={b} := (exceptionalW_eq X).mpr rfl
  have hl : {b}∈M.large := by
    apply mem_sdiff.mpr
    refine ⟨eq ▸ mem_image_of_mem _ hX,?_⟩
    intro hs
    have core := M.singleton_mem hs
    change {M.center {b}} ∈ (model {b}).cores at core
    simp [model,exceptionalModel] at core
    have size := congrArg Finset.card core
    simp [hc] at size
  have hinside : {b}∈M.large.filter (x∉·) := mem_filter.mpr ⟨hl,by simp [hb]⟩
  have extra : X∈M.members {b} := eq ▸ M.assigned_mem hX
  have hsize : 4≤Fintype.card V := by change 4≤Fintype.card (Fin (n+4)); rw [Fintype.card_fin]; omega
  refine ⟨M,x,rfl,fun _ h => all_centers (M:=M) (x:=x) rfl hsize (fun Y _ => ?_) h,
    by change ((star x 2)\star x 2).card=0; simp,?_⟩
  · change x∉exceptionalW x b c Y
    unfold exceptionalW
    split
    · simp [hb]
    split
    next h => simpa using h.choose_spec.2.1.symm
    next => simp
  · exact (card_pos.mpr ⟨X,extra⟩).trans_le
      (single_le_sum (f:=fun B => (M.members B).card) (fun _ _ => Nat.zero_le _) hinside)

end
end UniformWitnesses
