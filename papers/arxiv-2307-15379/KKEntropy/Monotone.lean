import KKEntropy.HigherUpper
import KKEntropy.Suspension

namespace KKEntropy.Higher
open Finset Real
open scoped Classical
noncomputable section

/-- A single rainbow simplex attains ratio one. -/
def simplex (d : ℕ) : Coloring (Fin d) d := fun e =>
  if h : ∃ i : Fin d,e=univ.erase i then some h.choose else none

private theorem univ_erase_inj {d : ℕ} {i j : Fin d} (h : univ.erase i=univ.erase j) : i=j := by
  by_contra ne
  have : i∈univ.erase j := by simp [ne]
  rw [←h] at this
  exact (notMem_erase i _) this

theorem simplex_face {d : ℕ} (i : Fin d) : simplex d (univ.erase i)=some i := by
  have hx : ∃ j : Fin d, univ.erase i=univ.erase j := ⟨i,rfl⟩
  rw [simplex,dif_pos hx]
  exact congrArg some (univ_erase_inj hx.choose_spec).symm

theorem simplex_edges {d : ℕ} (i : Fin d) : edges (simplex d) i={univ.erase i} := by
  ext e
  rw [mem_edges,mem_singleton]
  constructor
  · rintro ⟨_,hc⟩
    unfold simplex at hc
    split at hc
    · rename_i h
      exact (Option.some.inj hc) ▸ h.choose_spec
    · contradiction
  · rintro rfl
    exact ⟨by simp [card_erase_of_mem],simplex_face i⟩

theorem simplex_cliques (d : ℕ) : cliques (simplex d)={univ} := by
  ext S
  rw [mem_cliques,mem_singleton]
  constructor
  · rintro ⟨h,_⟩
    exact eq_of_subset_of_card_le (subset_univ _) (by simp [h])
  · rintro rfl
    exact ⟨by simp,fun i => ⟨i,mem_univ i,simplex_face i⟩⟩

theorem one_mem_ratios (d : ℕ) : 1∈ratios d := by
  refine ⟨Fin d,inferInstance,inferInstance,simplex d,fun i => ?_,?_⟩
  · rw [simplex_edges]; exact singleton_nonempty _
  · simp [ratio,simplex_cliques,simplex_edges]

theorem one_le_κ {d : ℕ} (hd : 2≤d) : 1≤κ d := le_csSup (ratios_bddAbove hd) (one_mem_ratios d)

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

theorem suspend_ratio (C : Coloring V d) (hd : 0<d) (ne : (cliques C).Nonempty) :
    ratio (suspend C)=ratio C := by
  classical
  have pos : ((cliques C).card:ℝ)≠0 := (Nat.cast_pos.mpr (card_pos.mpr ne)).ne'
  unfold ratio
  rw [cliques_suspend C hd,card_map,Fin.prod_univ_castSucc,edges_suspend_new,
    card_image_of_injective _ (map_injective Function.Embedding.some)]
  simp only [edges_suspend_old C hd,card_map,Nat.add_one_sub_one]
  have split := pow_succ ((cliques C).card:ℝ) (d-1)
  rw [show d-1+1=d by omega] at split
  rw [split,mul_div_mul_right _ _ pos]

/-- Proposition 3.5. -/
theorem proposition3_5 {d : ℕ} (hd : 3≤d) : κ d≤κ (d+1) := by
  apply csSup_le ⟨1,one_mem_ratios d⟩
  rintro r ⟨V,inst,dec,C,edges_non,rfl⟩
  by_cases ne : (cliques C).Nonempty
  · apply le_csSup (ratios_bddAbove (by omega))
    refine ⟨Option V,inferInstance,inferInstance,suspend C,?_,(suspend_ratio C (by omega) ne).symm⟩
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [edges_suspend_new]; exact ne.image _
    · rw [edges_suspend_old C (by omega)]; exact (edges_non i).map
  · have z : ratio C=0 := by simp [ratio,not_nonempty_iff_eq_empty.mp ne,show d-1≠0 by omega]
    rw [z]
    exact le_trans zero_le_one (one_le_κ (by omega))

private def faceAt (C : Coloring V 2) (S : cliques C) (i : Fin 2) : edges C i :=
  ⟨S.val.erase ((labels C S.property) i).val, (mem_edges ..).mpr
    ⟨by rw [card_erase_of_mem ((labels C S.property) i).property,cliques_uniform C _ S.property],
      labels_color C S.property i⟩⟩

private theorem union_faces (C : Coloring V 2) (S : cliques C) :
    (faceAt C S 0).val ∪ (faceAt C S 1).val=S.val := by
  have ne : ((labels C S.property) 0).val ≠ ((labels C S.property) 1).val := fun h =>
    (by decide : (0:Fin 2)≠1) ((labels C S.property).injective (Subtype.ext h))
  ext x
  change x∈S.val.erase _ ∪ S.val.erase _ ↔ x∈S.val
  simp only [mem_union,mem_erase]
  by_cases h : x=((labels C S.property) 0).val
  · subst x; simp [ne]
  · tauto

theorem κ_two : κ 2=1 := by
  refine le_antisymm (csSup_le ⟨1,one_mem_ratios 2⟩ ?_) (one_le_κ (by decide))
  rintro r ⟨V,inst,dec,C,ne,rfl⟩
  have inj : Function.Injective (fun S : cliques C => (faceAt C S 0,faceAt C S 1)) := by
    intro S T eq
    apply Subtype.ext
    rw [←union_faces C S,←union_faces C T]
    exact congrArg (fun p : ↥(edges C 0) × ↥(edges C 1) => p.1.val ∪ p.2.val) eq
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_coe,Fintype.card_prod] at bound
  have pos : 0 < ∏ i : Fin 2, ((edges C i).card:ℝ) := prod_pos fun i _ => Nat.cast_pos.mpr (card_pos.mpr (ne i))
  apply (div_le_iff₀ pos).mpr
  simpa [Fin.prod_univ_two] using (Nat.cast_le (α := ℝ)).mpr bound

end
end KKEntropy.Higher
