import EntropyTuran.Tents.CliquePattern

namespace EntropyTuran.Tents
open CliquePowers Extremal Finset Function
open scoped Classical
noncomputable section
variable {i N c : ℕ}

def positions (H : Finset (Cutoffs i N)) := H.biUnion Subtype.val

private theorem positions_count (H : Finset (Cutoffs i N)) (u : Fin N) (zero : u.val=0) :
    H.card ≤ ((positions H).erase u).card.choose i := by
  let M := positions H
  have first (T : Cutoffs i N) : u ∈ T.val := by
    obtain ⟨m,hm,hz⟩ := T.prop.1
    exact (show m=u from Fin.ext (hz.trans zero.symm)) ▸ hm
  let peeled (T : H) : ((M.erase u).powersetCard i) :=
    ⟨T.val.val.erase u,mem_powersetCard.mpr ⟨erase_subset_erase u (fun _ h => mem_biUnion.mpr ⟨T.val,T.prop,h⟩),
      by rw [card_erase_of_mem (first T.val),T.val.prop.2,Nat.add_sub_cancel]⟩⟩
  have inj : Injective peeled := by
    intro T S eq
    apply Subtype.ext
    apply Subtype.ext
    have same : T.val.val.erase u = S.val.val.erase u := congrArg Subtype.val eq
    rw [←insert_erase (first T.val),same,insert_erase (first S.val)]
  simpa only [Fintype.card_coe,card_powersetCard] using Fintype.card_le_of_injective peeled inj

private theorem pair_in_union (H : Finset (Cutoffs i N)) (T₀ : Cutoffs i N) (mem : T₀∈H)
    (x y : CutVertex c N) (hx : x ∈ cutSet univ (positions H)) (hy : y ∈ cutSet univ (positions H)) :
    ∃ F ∈ unionBags c H,x∈F ∧ y∈F := by
  have give (u v w : CutVertex c N) (T : Cutoffs i N) (hT : T∈H) (hu : u∈cutBag T.val w) (hv : v∈cutBag T.val w) :
      ∃F∈unionBags c H,u∈F ∧ v∈F :=
    ⟨cutBag T.val w,mem_biUnion.mpr ⟨T,hT,mem_image_of_mem _ (mem_univ w)⟩,hu,hv⟩
  have wings (a b : Fin N) (le : a≤b) (hb : b∈positions H) :
      ∃F∈unionBags c H,wing a∈F ∧ wing b∈F := by
    obtain ⟨T,mem,live⟩ := mem_biUnion.mp hb
    apply give _ _ (wing a) T mem ((wing_in_wing ..).mpr (Or.inl rfl))
    apply (wing_in_wing ..).mpr
    exact le.eq_or_lt.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨live,h⟩)
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      obtain ⟨m,_,_⟩ := T₀.prop.1
      exact give _ _ (wing m) T₀ mem (core_in_wing ..) (core_in_wing ..)
    | inr b => exact give _ _ (wing (OrderDual.ofDual b)) T₀ mem (core_in_wing ..) ((wing_in_wing ..).mpr (Or.inl rfl))
  | inr a =>
    cases y with
    | inl v => exact give _ _ (wing (OrderDual.ofDual a)) T₀ mem ((wing_in_wing ..).mpr (Or.inl rfl)) (core_in_wing ..)
    | inr b =>
      rcases le_total (OrderDual.ofDual a) (OrderDual.ofDual b) with le|le
      · exact wings _ _ le ((wing_mem_cut ..).mp hy)
      · obtain ⟨F,mem,hb,ha⟩ := wings _ _ le ((wing_mem_cut ..).mp hx)
        exact ⟨F,mem,ha,hb⟩

/-- The counting and embedding argument in Corollary 8.2. Removing the
common initial position leaves i different markers in each cutoff sequence.
Their union supports a covered pair between every two selected vertices. -/
theorem clique_into_union {k r i N : ℕ} (hk : 2 ≤ k) (rk : k ≤ r) (lt : i < k)
    (H : Finset (Cutoffs i N)) (card : H.card = (r-k+i).choose i+1) :
    Hom (cliqueExtension k r) (unionExtension (k-1-i) k H) := by
  let c := k-1-i
  have size : c+i+1=k := by dsimp [c]; omega
  obtain ⟨T,hT⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨u,hu,zero⟩ := T.prop.1
  let M := positions H
  have sub : T.val ⊆ M := fun _ h => mem_biUnion.mpr ⟨T,hT,h⟩
  have count := positions_count H u zero
  rw [card_erase_of_mem (sub hu),card] at count
  have enough : r-k+i+1 ≤ M.card-1 := by
    by_contra! less
    have small := Nat.choose_le_choose i (show M.card-1 ≤ r-k+i by omega)
    omega
  let S := cutSet (univ : Finset (Fin c)) M
  let E := cutSet (univ : Finset (Fin c)) T.val
  have es : E ⊆ S := cut_subset (fun _ _ => (core_mem_cut ..).mpr (mem_univ _))
    (fun _ h => (wing_mem_cut ..).mpr (sub ((wing_mem_cut ..).mp h)))
  have sc : S.card=c+M.card := by simp [S,cutSet_card]
  have ec : E.card=k := by simp [E,cutSet_card,T.prop.2]; omega
  have gen : generated (unionBags c H) E := by
    rcases cut_base_face (c:=c) T.val T.prop.1 T.prop.2 with empty | ⟨v,h⟩
    · change E=∅ at empty
      rw [empty,card_empty] at ec
      omega
    · exact ⟨_,mem_biUnion.mpr ⟨T,hT,mem_image_of_mem _ (mem_univ v)⟩,h⟩
  apply clique_into_extension hk rk (fun B h => (union_sizes H B h).trans_eq size) S E es (by omega) ec gen
  exact fun x hx y hy => pair_in_union H T hT x y hx hy

theorem clique_union_condition {k r : ℕ} (hk : 2 ≤ k) (rk : k ≤ r) :
    UnionCondition (singlePattern (cliqueExtension k r)) k r := by
  intro N i _ _ lt H card free
  obtain ⟨f,hf⟩ := clique_into_union hk rk lt H card
  let e := Fintype.equivFin (ExtensionVertex (maximalFaces (cliqueGenerators k r)) k)
  apply free _ _ ⟨e,rfl⟩
  refine ⟨f ∘ e.symm,?_⟩
  intro E mem
  obtain ⟨D,hD,rfl⟩ := mem_image.mp mem
  simpa [image_image,Function.comp_def] using hf D hD

/-- Corollary 8.2. The Turán density of the extended partial graph equals the
blowup density of the complete r-vertex k-graph and its numerical value. -/
theorem corollary8_2 {k r : ℕ} (hk : 2 ≤ k) (rk : k ≤ r) :
    turanDensity (singlePattern (cliqueExtension k r)) k = Spectral.radius (completeEdges r k) k 1 ∧
    turanDensity (singlePattern (cliqueExtension k r)) k = (r.descFactorial k:ℝ)/(r:ℝ)^k := by
  let F := singlePattern (cliqueExtension k r)
  have uf := singlePattern_uniform (extension_uniform _ (clique_sizes hk rk))
  have upper := union_density_upper F (by omega) rk uf (clique_union_condition hk rk)
  have low := radius_le_blowupSup (F:=F) (complete_uniform r k)
    ((singlePattern_homFree _ _).mpr (complete_avoids hk rk))
  rw [←theorem1_5 F k uf] at low
  have full := complete_density_lower (by omega : 0 < k) rk
  exact ⟨le_antisymm (upper.trans full) low,le_antisymm upper (full.trans low)⟩

end
end EntropyTuran.Tents
