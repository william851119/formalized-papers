import ColorfulKK.PartSampling

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)
variable (ne : Nonempty (Ω G)) {hr : 3≤r} (H : Extremal G)
theorem equality_properties (hr : 3≤r) (H : Extremal G) : ExactProperties G (Ordered.law ne) hr :=
  lemma6_1 G (Ordered.law ne) hr (G.uniform_symmetric ne) (edge_state G hr H ne).1

private theorem part_weight_eq (E : ExactProperties G (Ordered.law ne) hr) :
    (fullWeights G (Ordered.law ne)).mass 0=((parts G).card:ℝ)⁻¹ := by
  rw [E.first,parts_card G ne E,Nat.cast_pow,Nat.cast_sub (by omega),Nat.cast_one,one_div]

set_option maxHeartbeats 950000 in
include H hr in
/-- Lemma 6.2. Select one of the parts uniformly, then select two independent
uniform vertices of it. The same parts arise from every ordered triangle. -/
theorem lemma6_2 :
    firstPair G ne=drawPair G (uniform (diagonal G) (diagonal_live G ne)) ∧
    ∀a : Ω G,univ.image (fun j : SplitCell G a=>splitFiber G j.1 a j.2)=parts G := by
  have E := equality_properties G ne hr H
  refine ⟨?_,split_family G ne (edge_state G hr H ne).1 (hr:=hr)⟩
  apply sampling_ext G _ _ (fun _ _=>first_supported G ne)
  intro B D x y hx hy
  rw [firstPair,first_pair_law G ne E,draw_mass G ne E _ B D hx hy]
  have cell : cellLaw G ne x=drawPart G B := by
    rw [cellLaw,(on_part G ne E B.prop hx).1,dif_pos (parts_inhabited G B.prop)]; rfl
  change (marginal G ne).mass x*(cellLaw G ne x).mass y=_
  rw [cell,part_probability G ne E B.prop x hx,part_weight_eq G ne E]
  by_cases diff : B=D
  · subst D
    simp only [drawPart,uniform_mass,if_pos hy,if_pos ((mem_diagonal G _ _).mpr rfl),diagonal_card,div_eq_mul_inv]
  · have off : y∉B.val := fun h=>disjoint_left.mp (parts_disjoint G ne E B.prop D.prop (fun e=>diff (Subtype.ext e))) h hy
    simp [drawPart,uniform_mass,off,mem_diagonal,diff]

include H hr in
/-- Lemma 6.3. Two distinct parts are sampled without replacement, followed by
independent uniform draws in the two parts. All parts have the same cardinality,
and every two distinct parts form a complete monochromatic bipartite graph. -/
theorem lemma6_3 :
    push (Ordered.law ne) (G.pair 0 1)=
      drawPair G (uniform (univ : Finset (Part G)).offDiag (offdiag_live G ne (equality_properties G ne hr H))) ∧
    (∀B D : Part G,B.val.card=D.val.card) ∧
    (∀B D : Part G,B≠D→∃c : Fin r,∀x∈B.val,∀y∈D.val,G.color x y=some c) := by
  have E := equality_properties G ne hr H
  refine ⟨?_,fun B D=>parts_balanced G ne H E B.prop D.prop,?_⟩
  · apply sampling_ext G _ _ (fun _ _=>edge_supported G ne)
    intro B D x y hx hy
    rw [draw_mass G ne E _ B D hx hy,uniform_mass]
    by_cases diff : B=D
    · subst D
      simp [same_mass G ne E B.prop hx hy]
    · have mem : (B,D)∈(univ : Finset (Part G)).offDiag := mem_offDiag.mpr ⟨mem_univ _,mem_univ _,diff⟩
      rw [if_pos mem,cross_mass G ne E B.prop D.prop (fun e=>diff (Subtype.ext e)) hx hy,
        part_probability G ne E B.prop x hx,part_probability G ne E D.prop y hy,part_weight_eq G ne E,
        offDiag_card,card_univ,Fintype.card_coe]
      let k := (parts G).card
      have two : 2≤k := by
        change 2≤(parts G).card
        rw [parts_card G ne E]
        exact (show 2≤4 by decide).trans (Nat.pow_le_pow_left (show 2≤r-1 by omega) 2)
      have kp : (1:ℝ)<k := by exact_mod_cast (show 1<k by omega)
      have dpos : (0:ℝ)<D.val.card := Nat.cast_pos.mpr (card_pos.mpr (parts_inhabited G D.prop))
      have bpos : (0:ℝ)<B.val.card := Nat.cast_pos.mpr (card_pos.mpr (parts_inhabited G B.prop))
      change ((k:ℝ)⁻¹/_)*((k:ℝ)⁻¹/_)/(1-(k:ℝ)⁻¹)=(((k*k-k:ℕ):ℝ))⁻¹*_*_
      rw [Nat.cast_sub (by nlinarith : k≤k*k),Nat.cast_mul]
      have kp0 : (k:ℝ)≠0 := by linarith
      have m1 : (k:ℝ)-1≠0 := by linarith
      rw [show (k:ℝ)*k-k=k*(k-1) by ring]
      field_simp
  · intro B D diff
    have live := quotient_complete G ne H E diff
    cases col : (quotientGraph G).color B D with
    | none => simp [col] at live
    | some c => exact ⟨c,fun _ hx _ hy=>(quotient_color G ne H E B D hx hy).symm.trans col⟩

end
end ColorfulKK.Triangle
