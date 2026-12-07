import RedBlue.HortonPairs

namespace RedBlue.HortonPair
open ConvexHoles Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {R B : Finset Point}

/-- Counting consecutive pairs from a half containing at least half the red
points. A red right endpoint is paired with its predecessor. -/
theorem count_from_red_half (P : HortonPair (n+1) R B) (dis : Disjoint R B)
    (sizeR : R.card=n+1) (big : 8≤n+1)
    (many : n+1 ≤ 2*(indices P.X R).card) :
    (n+1)^2 ≤ 32*(triangles R B Set.univ).card := by
  let Xr := indices P.X R
  let Yr := indices P.Y R
  let Yb := indices P.Y B
  let E := univ.filter (fun i : Fin n => P.X i.succ∈R)
  let RR := E.filter (fun i => P.X i.castSucc∈R)
  let BR := E.filter (fun i => P.X i.castSucc∉R)
  let total := (triangles R B Set.univ).card
  have colorsY (i : Fin (n+1)) : P.Y i∉R ↔ P.Y i∈B := by
    have mem : P.Y i ∈ R∪B := P.cover ▸ mem_union_right _ (mem_image_of_mem P.Y (mem_univ i))
    exact ⟨fun no => (mem_union.mp mem).resolve_left no,fun blue red => disjoint_left.mp dis red blue⟩
  have colorsX (i : Fin (n+1)) (nr : P.X i∉R) : P.X i∈B := by
    have mem : P.X i ∈ R∪B := P.cover ▸ mem_union_left _ (mem_image_of_mem P.X (mem_univ i))
    exact (mem_union.mp mem).resolve_left nr
  have sumR : Xr.card+Yr.card=n+1 := (P.halves_card (C:=R) subset_union_left).trans sizeR
  have sumY : Yr.card+Yb.card=n+1 := by
    have h := card_filter_add_card_filter_not (s:=univ) (fun i : Fin (n+1) => P.Y i∈R)
    have eq := (univ : Finset (Fin (n+1))).filter_congr (fun i _ => colorsY i)
    simpa only [Yr,Yb,indices,eq,card_univ,Fintype.card_fin] using h
  have xrCount : Xr.card ≤ E.card+1 := by
    change (univ.filter (fun i : Fin (n+1) => P.X i∈R)).card ≤ E.card+1
    rw [Fin.card_filter_univ_succ]
    split_ifs <;> change _ ≤ (univ.filter (fun i : Fin n => P.X i.succ∈R)).card+1 <;> omega
  have rrBr : RR.card+BR.card=E.card := card_filter_add_card_filter_not ..
  have missBound : BR.card ≤ Yr.card := by
    let missing := univ.filter (fun i : Fin (n+1) => P.X i∉R)
    have cap : BR.card ≤ missing.card := by
      apply card_le_card_of_injOn (fun i : Fin n => i.castSucc)
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
      · exact (Fin.castSucc_injective _).injOn
    have eq : Xr.card + missing.card=n+1 := by
      simpa only [Xr,indices,missing,card_univ,Fintype.card_fin] using
        card_filter_add_card_filter_not (s:=univ) (fun i : Fin (n+1) => P.X i∈R)
    omega
  have countRR : RR.card*Yb.card ≤ total := by
    rw [←card_product]
    apply card_le_card_of_injOn P.edgeTriangle _ P.edgeTriangle_injective.injOn
    rintro ⟨i,j⟩ h
    obtain ⟨ii,jj⟩ := mem_product.mp h
    obtain ⟨ei,xi⟩ := mem_filter.mp ii
    exact P.edgeTriangle_mem dis i j (mem_filter.mp ei).2 (Or.inl ⟨xi,(mem_filter.mp jj).2⟩)
  have countBR : BR.card*Yr.card ≤ total := by
    rw [←card_product]
    apply card_le_card_of_injOn P.edgeTriangle _ P.edgeTriangle_injective.injOn
    rintro ⟨i,j⟩ h
    obtain ⟨ii,jj⟩ := mem_product.mp h
    obtain ⟨ei,xi⟩ := mem_filter.mp ii
    exact P.edgeTriangle_mem dis i j (mem_filter.mp ei).2 (Or.inr ⟨colorsX _ xi,(mem_filter.mp jj).2⟩)
  change n+1 ≤ 2*Xr.card at many
  change (n+1)^2 ≤ 32*total
  by_cases abundant : n+1 ≤ 8*RR.card
  · have blues : n+1 ≤ 4*Yb.card := by omega
    calc (n+1)^2 = (n+1)*(n+1) := sq _
         _ ≤ (8*RR.card)*(4*Yb.card) := Nat.mul_le_mul abundant blues
         _ = 32*(RR.card*Yb.card) := by ring
         _ ≤ 32*total := Nat.mul_le_mul_left _ countRR
  · have mixed : n+1 ≤ 8*BR.card := by omega
    have reds : n+1 ≤ 4*Yr.card := by omega
    calc (n+1)^2 = (n+1)*(n+1) := sq _
         _ ≤ (8*BR.card)*(4*Yr.card) := Nat.mul_le_mul mixed reds
         _ = 32*(BR.card*Yr.card) := by ring
         _ ≤ 32*total := Nat.mul_le_mul_left _ countBR

end
end RedBlue.HortonPair
