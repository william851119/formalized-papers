import ColorfulKK.PairLaw
import ColorfulKK.EdgeSupport

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)
variable (ne : Nonempty (Ω G)) {hr : 3≤r} (H : Extremal G) (E : ExactProperties G (Ordered.law ne) hr)

include E in
theorem vertex_mass_pos {B : Finset V} (b : B∈parts G) {x : V} (hx : x∈B) :
    0<(marginal G ne).mass x := by
  rw [part_probability G ne E b x hx]
  exact div_pos (weight_pos G ne E).1 (Nat.cast_pos.mpr (card_pos.mpr (parts_inhabited G b)))

include H E in
theorem cross_present {B D : Finset V} (b : B∈parts G) (d : D∈parts G) (diff : B≠D)
    {x y : V} (hx : x∈B) (hy : y∈D) : (x,y)∈G.directed := by
  rw [←(edge_state G hr H ne).2.1,mem_support,cross_mass G ne E b d diff hx hy]
  exact div_pos (mul_pos (vertex_mass_pos G ne E b hx) (vertex_mass_pos G ne E d hy)) (sub_pos.mpr (weight_pos G ne E).2)

include H E in
theorem same_missing {B : Finset V} (b : B∈parts G) {x y : V} (hx : x∈B) (hy : y∈B) :
    G.color x y=none := by
  by_contra h
  have hit := (G.mem_directed_iff x y).mpr (Option.isSome_iff_ne_none.mpr h)
  rw [←(edge_state G hr H ne).2.1,mem_support,same_mass G ne E b hx hy] at hit
  exact (lt_irrefl _ hit)

include ne hr H in
theorem edge_sample {x y : V} (hit : (x,y)∈G.directed) :
    ∃a : Ω G,G.vertex 0 a=x ∧ G.vertex 1 a=y := by
  rw [←(edge_state G hr H ne).2.1,mem_support,push_mass_pos_iff] at hit
  obtain ⟨a,e,_⟩ := hit
  exact ⟨a,congrArg Prod.fst e,congrArg Prod.snd e⟩

include ne hr H in
theorem isolated_outside {x : V} (off : x∉(parts G).biUnion id) (y : V) : G.color x y=none := by
  by_contra h
  obtain ⟨a,hx,_⟩ := edge_sample G ne H (hr:=hr) ((G.mem_directed_iff x y).mpr (Option.isSome_iff_ne_none.mpr h))
  exact off (mem_biUnion.mpr ⟨fiber G 0 a,mem_image_of_mem _ (mem_univ a),hx ▸ apex_in_fiber G a⟩)

omit [DecidableEq V] in
theorem first_preserves {a : Ω G} {u : V} (can : Candidate G 0 a u) :
    G.color u (G.vertex 1 a)=G.edgeColor 0 1 a := by
  obtain ⟨x,e,rfl⟩ := can
  have restEq : G.pair 1 2 a=G.pair 1 2 x := congrArg Prod.fst e
  have colorEq : (G.edgeColor 0 1 a,G.edgeColor 0 2 a)=(G.edgeColor 0 1 x,G.edgeColor 0 2 x) := congrArg Prod.snd e
  exact (congrArg (G.color (G.vertex 0 x)) (congrArg Prod.fst restEq)).trans (congrArg Prod.fst colorEq).symm

include H E in
theorem monochrome_left {B D : Finset V} (b : B∈parts G) (d : D∈parts G)
    {x x' y : V} (hx : x∈B) (hx' : x'∈B) (hy : y∈D) : G.color x' y=G.color x y := by
  by_cases eq : B=D
  · subst D; rw [same_missing G ne H E b hx' hy,same_missing G ne H E b hx hy]
  obtain ⟨a,ax,ay⟩ := edge_sample G ne H (hr:=hr) (cross_present G ne H E b d eq hx hy)
  have cell : fiber G 0 a=B := (part_vertex G ne E a).symm.trans ((congrArg (part G) ax).trans (on_part G ne E b hx).1)
  have can := (mem_fiber G 0 a x').mp (cell.symm ▸ hx')
  simpa only [Graph.edgeColor,ax,ay] using first_preserves G can

include H E in
theorem biclique {B D : Finset V} (b : B∈parts G) (d : D∈parts G)
    {x x' y y' : V} (hx : x∈B) (hx' : x'∈B) (hy : y∈D) (hy' : y'∈D) :
    G.color x' y'=G.color x y := by
  calc
    G.color x' y'=G.color x y' := monochrome_left G ne H E b d hx hx' hy'
    _=G.color y' x := G.symm _ _
    _=G.color y x := monochrome_left G ne H E d b hy hy' hx
    _=_ := G.symm _ _

include H E in
theorem parts_balanced {B D : Finset V} (b : B∈parts G) (d : D∈parts G) : B.card=D.card := by
  by_cases diff : B=D
  · rw [diff]
  have many := parts_card G ne E
  have four : 4≤(parts G).card := by
    rw [many]
    exact Nat.pow_le_pow_left (show 2≤r-1 by omega) 2
  have more : ¬ parts G⊆{B,D} := by
    intro sub
    have hi := card_le_card sub
    have two := card_insert_le B ({D} : Finset (Finset V))
    simp only [card_singleton] at two
    omega
  obtain ⟨K,k,off⟩ := not_subset.mp more
  simp only [mem_insert,mem_singleton,not_or] at off
  obtain ⟨x,hx⟩ := parts_inhabited G b
  obtain ⟨y,hy⟩ := parts_inhabited G d
  obtain ⟨z,hz⟩ := parts_inhabited G k
  have equal := ((edge_state G hr H ne).2.2 _ (cross_present G ne H E b k (Ne.symm off.1) hx hz)).trans
    ((edge_state G hr H ne).2.2 _ (cross_present G ne H E d k (Ne.symm off.2) hy hz)).symm
  rw [cross_mass G ne E b k (Ne.symm off.1) hx hz,cross_mass G ne E d k (Ne.symm off.2) hy hz] at equal
  have hxy := mul_right_cancel₀ (vertex_mass_pos G ne E k hz).ne' ((div_left_inj' (sub_pos.mpr (weight_pos G ne E).2).ne').mp equal)
  rw [part_probability G ne E b x hx,part_probability G ne E d y hy] at hxy
  have bp : (0:ℝ)<B.card := Nat.cast_pos.mpr (card_pos.mpr (parts_inhabited G b))
  have dp : (0:ℝ)<D.card := Nat.cast_pos.mpr (card_pos.mpr (parts_inhabited G d))
  have he := (div_eq_div_iff bp.ne' dp.ne').mp hxy
  exact_mod_cast (mul_left_cancel₀ (weight_pos G ne E).1.ne' he).symm

end
end ColorfulKK.Triangle
