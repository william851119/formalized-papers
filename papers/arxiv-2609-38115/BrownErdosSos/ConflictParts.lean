import BrownErdosSos.SharedVertices

namespace BrownErdosSos.Alteration
open Finset Packing
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N q r t a b : ℕ}
variable {S : Seed V r t} {F : Fin q→Transversal V N} {D : Fin q→Graph V}

theorem copy_edge_inside {f : Transversal V N} {e : Finset (V×Fin N)} {B : Graph V}
    (h : e∈relabel (embed f) B) : e⊆copyPoints f := by
  obtain ⟨p,_,rfl⟩ := mem_map.mp h
  exact map_subset_map.mpr (subset_univ p)

theorem ValidParts.card_union (ok : ValidParts S F D a) (tr : t<r) :
    (unionParts F D).card=∑i,(D i).card := by
  unfold unionParts
  rw [card_biUnion]
  · simp
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro e ei ej
    have n := uniform_relabel _ (S.uniformE.mono (ok.2.1 i).1) e ei
    have le := (card_le_card (subset_inter (copy_edge_inside ei) (copy_edge_inside ej))).trans (ok.1 i j ne)
    omega

theorem ValidParts.arity (ok : ValidParts S F D a) (tr : t<r) : q≤a := by
  have le := sum_le_sum (s:=(univ : Finset (Fin q))) (fun i _=>show 1≤(D i).card from card_pos.mpr (ok.2.1 i).2)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]
    using le.trans (by rw [←ok.card_union tr]; exact ok.2.2)

theorem ValidParts.vertex_lower (ok : ValidParts S F D a) (tr : t<r) (friendly : Friendly S a b)
    (i : Fin q) : (r-t)*(D i).card+t≤(vertices (D i)).card := by
  obtain ⟨sub,ne⟩ := ok.2.1 i
  have pos := card_pos.mpr ne
  by_cases single : (D i).card=1
  · obtain ⟨e,he⟩ := card_eq_one.mp single
    have mem := sub (he ▸ mem_singleton_self e)
    rw [single,Nat.mul_one,he]
    simpa [vertices,S.uniformE e mem] using (show r-t+t≤r by omega)
  · have sz : (D i).card≤a := by
      have le := single_le_sum (s:=(univ : Finset (Fin q))) (f:=fun j=>(D j).card)
        (fun j _=>Nat.zero_le _) (mem_univ i)
      rw [←ok.card_union tr] at le
      exact le.trans ok.2.2
    have lower := friendly.sparse _ (by omega) sz _ sub rfl
    omega

def partPoints (F : Fin q→Transversal V N) (D : Fin q→Graph V) (i : Fin q) :=
  (vertices (D i)).map (embed (F i))

theorem partPoints_subset (F : Fin q→Transversal V N) (D : Fin q→Graph V) (i : Fin q) :
    partPoints F D i⊆copyPoints (F i) := map_subset_map.mpr (subset_univ _)

theorem part_excess (F : Fin q→Transversal V N) (D : Fin q→Graph V) :
    excess (partPoints F D)+(vertices (unionParts F D)).card=∑i,(vertices (D i)).card := by
  have total := excess_add_union (partPoints F D)
  calc
    _ = excess (partPoints F D)+(univ.biUnion (partPoints F D)).card := by rw [unionParts_vertices]; rfl
    _ = _ := by simpa only [partPoints,card_map] using total

theorem ValidParts.overlap_bound (ok : ValidParts S F D a) (tr : t<r) (friendly : Friendly S a b) :
    (r-t)*(unionParts F D).card+q*t ≤ excess (partPoints F D)+(vertices (unionParts F D)).card := by
  rw [part_excess,ok.card_union tr]
  simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,←mul_sum] using
    (sum_le_sum (s:=univ) (fun i _=>ok.vertex_lower tr friendly i))

theorem part_excess_le (F : Fin q→Transversal V N) (D : Fin q→Graph V) :
    excess (partPoints F D)≤vertexOverlap F :=
  (excess_mono (partPoints_subset F D)).trans_eq (excess_copyPoints F)

theorem supercritical_overlap (ok : ValidParts S F D a) (tr : t<r) (ht : 0<t) (two : 2≤q)
    (friendly : Friendly S a b) (small : (vertices (unionParts F D)).card≤(r-t)*(unionParts F D).card+t-1) :
    t*q-t+1≤vertexOverlap F := by
  have le := ok.overlap_bound tr friendly
  have cap := part_excess_le F D
  have many : t≤q*t := by simpa using Nat.mul_le_mul_right t (show 1≤q by omega)
  rw [Nat.mul_comm t q]
  omega

end
end BrownErdosSos.Alteration
