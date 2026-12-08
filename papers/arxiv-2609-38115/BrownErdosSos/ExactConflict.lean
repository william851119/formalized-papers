import BrownErdosSos.ConflictParts
import BrownErdosSos.JunctionForest

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N q r t a b : ℕ}
variable {S : Seed V r t} {F : Fin q→Transversal V N} {D : Fin q→Graph V}

theorem shared_mark_retained (F : Fin q→Transversal V N) (D : Fin q→Graph V)
    (retained : excess (partPoints F D)=vertexOverlap F) {B : Graph V} {z : Mark B N}
    (hz : z∈junctions B F) {i : Fin q} (hi : i∈junctionScope F z) : z.1.val⊆vertices (D i) := by
  have two := (mem_filter.mp hz).2
  obtain ⟨u,hu,w,hw,uw⟩ := one_lt_card.mp two
  have other : ∃j∈junctionScope F z,i≠j := by
    by_cases e : i=u
    · exact ⟨w,hw,e ▸ uw⟩
    · exact ⟨u,hu,e⟩
  obtain ⟨j,hj,ne⟩ := other
  have same := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  intro x hx
  have coord := congrFun same ⟨x,hx⟩
  have ei : embed (F i) x∈copyPoints (F i) := mem_map.mpr ⟨x,mem_univ _,rfl⟩
  have ej : embed (F i) x∈copyPoints (F j) :=
    mem_map.mpr ⟨x,mem_univ _,Prod.ext rfl coord.symm⟩
  have inPart := shared_retained (partPoints_subset F D)
    (retained.trans (excess_copyPoints F).symm) ne ei ej
  obtain ⟨y,hy,eq⟩ := mem_map.mp inPart
  exact (embed (F i)).injective eq ▸ hy

theorem exact_minimum (ok : ValidParts S F D a) (tr : t<r) (friendly : Friendly S a b)
    (exactV : (vertices (unionParts F D)).card=(r-t)*(unionParts F D).card+t) :
    t*q-t≤vertexOverlap F := by
  have lower := ok.overlap_bound tr friendly
  have cap := part_excess_le F D
  rw [exactV] at lower
  rw [Nat.mul_comm t q]
  omega

/-- Fact 3.18 before the contradiction. With both minimum vertex excess and
maximum forest excess, all pieces are tight, even, and have at least b+1 edges. -/
theorem fact3_18 (ok : ValidParts S F D a) (tr : t<r) (friendly : Friendly S a b)
    (odd : Odd b) (width : b+2≤a) (two : 2≤q)
    (forest : (junctionGraph (dangerous S b) F).IsAcyclic)
    (exactV : (vertices (unionParts F D)).card=(r-t)*(unionParts F D).card+t)
    (eqV : vertexOverlap F=t*q-t) (eqD : dangerousOverlap (dangerous S b) F=q-1) :
    (∀ i, (vertices (D i)).card=(r-t)*(D i).card+t ∧ b+1≤(D i).card ∧ Even (D i).card) ∧
      Even (unionParts F D).card ∧ b+2<(unionParts F D).card := by
  have lower := ok.overlap_bound tr friendly
  have cap := part_excess_le F D
  have t_le : t≤q*t := by simpa using Nat.mul_le_mul_right t (show 1≤q by omega)
  rw [Nat.mul_comm t q] at eqV
  rw [exactV] at lower
  have retained : excess (partPoints F D)=vertexOverlap F := by omega
  have vSum := part_excess F D
  rw [exactV,retained,eqV] at vSum
  have sumEq : ∑i,((r-t)*(D i).card+t)=∑i,(vertices (D i)).card := by
    rw [sum_add_distrib,←mul_sum,←ok.card_union tr]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    omega
  have each (i : Fin q) : (vertices (D i)).card=(r-t)*(D i).card+t ∧ b+1≤(D i).card ∧ Even (D i).card := by
    have tight : (vertices (D i)).card=(r-t)*(D i).card+t := by
      apply le_antisymm _ (ok.vertex_lower tr friendly i)
      by_contra! bad
      exact sumEq.not_lt (sum_lt_sum (fun j _=>ok.vertex_lower tr friendly j) ⟨i,mem_univ _,bad⟩)
    obtain ⟨z,hz,hi⟩ := junction_at_equality _ F two forest eqD i
    have covers := shared_mark_retained F D retained hz hi
    have muEq := fact3_9 S friendly odd width z.1.val z.1.prop
    have gt : (b : WithTop ℕ)<mu S.E (r-t) t z.1.val := by rw [muEq]; exact_mod_cast Nat.lt_succ_self b
    have large := (lt_mu_iff ..).mp gt (D i) (ok.2.1 i).1 ⟨(ok.2.1 i).2,tight.le⟩ covers
    have sz : (D i).card≤a := by
      have le := single_le_sum (s:=(univ : Finset (Fin q))) (f:=fun j=>(D j).card)
        (fun j _=>Nat.zero_le _) (mem_univ i)
      rw [←ok.card_union tr] at le
      exact le.trans ok.2.2
    refine ⟨tight,large,?_⟩
    by_contra notEven
    have oddD := Nat.not_even_iff_odd.mp notEven
    have three : 3≤(D i).card := by obtain ⟨u,hu⟩ := odd; obtain ⟨v,hv⟩ := oddD; omega
    exact tight.not_gt (friendly.oddFree _ three sz oddD _ (ok.2.1 i).1 rfl)
  refine ⟨each,?_⟩
  rw [ok.card_union tr]
  have high := sum_le_sum (s:=univ) (fun i _=>(each i).2.1)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at high
  have lower2 := Nat.mul_le_mul_right (b+1) two
  constructor
  · choose halves values using fun i=>(each i).2.2
    exact ⟨∑i,halves i,by simp only [values,sum_add_distrib]⟩
  · obtain ⟨u,hu⟩ := odd
    omega

theorem exact_dichotomy (ok : ValidParts S F D a) (tr : t<r) (friendly : Friendly S a b)
    (odd : Odd b) (width : b+2≤a) (two : 2≤q)
    (forest : (junctionGraph (dangerous S b) F).IsAcyclic)
    (exactV : (vertices (unionParts F D)).card=(r-t)*(unionParts F D).card+t)
    (forbidden : (unionParts F D).card≤b+2 ∨ Odd (unionParts F D).card) :
    t*q-t+1≤vertexOverlap F ∨ (vertexOverlap F=t*q-t ∧ dangerousOverlap (dangerous S b) F≤q-2) := by
  by_cases high : t*q-t+1≤vertexOverlap F
  · exact Or.inl high
  have low := exact_minimum ok tr friendly exactV
  have eq : vertexOverlap F=t*q-t := by omega
  have cap := (fact3_17 _ F (by omega) forest).1
  refine Or.inr ⟨eq,?_⟩
  by_contra! bad
  have result := (fact3_18 ok tr friendly odd width two forest exactV eq (by omega)).2
  exact forbidden.elim (fun small=>result.2.not_ge small) (fun h=>Nat.not_even_iff_odd.mpr h result.1)

end
end BrownErdosSos.Alteration
