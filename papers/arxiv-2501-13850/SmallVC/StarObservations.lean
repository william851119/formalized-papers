import SmallVC.WitnessEndpoints
import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Data.Real.Basic

namespace SmallVC
open Finset Polynomial
open scoped Classical
noncomputable section
variable {n d s : ℕ}

/-- Section 1.3. Any prescribed number of noncentral vertices gives a
missing trace in each member of the full star. -/
theorem star_witness (a : Fin n) (hs : s≤d) : UniformWitness (fullStar a d) s := by
  intro A hA
  obtain ⟨inLayer,center⟩ := mem_filter.mp hA
  have size := mem_layer.mp inLayer
  obtain ⟨W,sub,ws⟩ := exists_subset_card_eq (s:=A.erase a)
    (show s≤(A.erase a).card by rw [card_erase_of_mem center,size]; omega)
  refine ⟨W,⟨sub.trans (erase_subset ..),?_⟩,ws⟩
  intro X hx eq
  exact notMem_erase a A (sub (eq ▸ mem_inter.mpr ⟨center,(mem_filter.mp hx).2⟩))

/-- Section 1.1. The full star shatters a d-set off its center as soon
as there are d further vertices available to complete its traces. -/
theorem star_vcDim (a : Fin n) (hn : 2*d+1≤n) : (fullStar a d).vcDim = d := by
  apply le_antisymm
  · apply (vcDim_le_iff (fun A h => mem_layer.mp (mem_filter.mp h).1 : Uniform (fullStar a d) (d+1))).mpr
    intro A hA
    obtain ⟨W,w,_⟩ := star_witness (s:=0) a (Nat.zero_le _) A hA
    exact ⟨W,w⟩
  · obtain ⟨S,sub,sc⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n)).erase a)
      (show d≤(univ.erase a).card by simp; omega)
    have fresh : a∉S := fun h => notMem_erase _ _ (sub h)
    let pool := (insert a S)ᶜ
    have room : d≤pool.card := by
      rw [show pool=(insert a S)ᶜ by rfl,card_compl,card_insert_of_notMem fresh,sc,Fintype.card_fin]
      omega
    have sh : (fullStar a d).Shatters S := by
      intro T ts
      have st := card_le_card ts
      obtain ⟨U,us,uc⟩ := exists_subset_card_eq (s:=pool) ((Nat.sub_le d T.card).trans room)
      have off {x} (hx : x∈U) : x≠a ∧ x∉S := by
        simpa [pool] using us hx
      have apart : Disjoint T U := disjoint_left.mpr (fun _ xt xu => (off xu).2 (ts xt))
      have aout : a∉T∪U := fun h => (mem_union.mp h).elim (fun ht => fresh (ts ht)) (fun hu => (off hu).1 rfl)
      refine ⟨insert a (T∪U),mem_filter.mpr ⟨mem_layer.mpr ?_,mem_insert_self ..⟩,?_⟩
      · rw [card_insert_of_notMem aout,card_union_of_disjoint apart,uc]
        omega
      · ext x
        simp only [mem_inter,mem_insert,mem_union]
        constructor
        · rintro ⟨xs,rfl|xt|xu⟩
          · exact (fresh xs).elim
          · exact xt
          · exact ((off xu).2 xs).elim
        · exact fun xt => ⟨ts xt,Or.inr (Or.inl xt)⟩
    simpa [sc] using sh.card_le_vcDim

/-- At the printed EKR boundary n=2d+1 the whole layer intersects,
and for positive d it is strictly larger than the full star. -/
theorem star_ekr_boundary (hd : 0<d) (a : Fin (2*d+1)) :
    (↑(layer (Fin (2*d+1)) (d+1)) : Set (Finset (Fin (2*d+1)))).Intersecting ∧
    (fullStar a d).card < (layer (Fin (2*d+1)) (d+1)).card := by
  constructor
  · intro X hx Y hy dis
    have cap := card_le_univ (X∪Y)
    rw [card_union_of_disjoint dis,mem_layer.mp hx,mem_layer.mp hy,Fintype.card_fin] at cap
    omega
  · rw [fullStar_card,layer_card,Fintype.card_fin,Nat.add_sub_cancel,Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))

/-- The maximality assertion at the threshold printed after Question 1.2. -/
def printedStarMaximum : Prop :=
  ∀ n d, 2*d+1≤n → ∀ a : Fin n, ∀ F : Finset (Finset (Fin n)), Uniform F (d+1) →
    (F : Set (Finset (Fin n))).Intersecting → F.card≤(fullStar a d).card

theorem not_printedStarMaximum : ¬printedStarMaximum := by
  intro h
  obtain ⟨meet,larger⟩ := star_ekr_boundary (d:=1) (by decide) 0
  exact larger.not_ge (h 3 1 (by decide) 0 _ (fun _ hx => mem_layer.mp hx) meet)

/-- Corrected EKR range in the introduction. -/
theorem star_maximum {F : Finset (Finset (Fin n))} (a : Fin n) (hn : 2*(d+1)≤n)
    (un : Uniform F (d+1)) (meet : (F : Set (Finset (Fin n))).Intersecting) :
    F.card≤(fullStar a d).card := by
  have wit : UniformWitness F 0 := fun X hx => ⟨∅,⟨empty_subset _,
    fun Y hy eq => meet hx hy (disjoint_iff_inter_eq_empty.mpr eq)⟩,card_empty⟩
  simpa only [fullStar_card,Fintype.card_fin] using theorem1_6_endpoints hn un wit (.inl rfl)

/-- Question 1.2 asks for this extremal cardinality. -/
def maxUniformVC (n d : ℕ) : ℕ :=
  ((layer (Fin n) (d+1)).powerset.filter (fun F => F.vcDim≤d)).sup card

/-- The full uniform-witness conjecture as posed in 2025. -/
def uniformWitnessConjecture (d s : ℕ) : Prop :=
  s≤d → ∀ n, 2*(d+1)≤n → ∀ F : Finset (Finset (Fin n)),
    Uniform F (d+1) → UniformWitness F s → F.card≤(n-1).choose d

/-- The value suggested after Theorem 1.4 and again in Section 6. -/
def suggestedMaximum (d : ℕ) : Prop :=
  ∃ N, ∀ n≥N, maxUniformVC n d = (n-1).choose d+(n-4).choose (d-2)

/-- Section 6's proposed stability estimate for fixed witness size s,
in the parameters for which the conjectural size bound holds. -/
def proposedWitnessStability (d s : ℕ) : Prop :=
  s≤d → uniformWitnessConjecture d s →
  ∃ c : ℝ, 0<c ∧ ∃ N, ∀ n≥N, ∀ F : Finset (Finset (Fin n)),
    Uniform F (d+1) → UniformWitness F s → (∀ a, ∃ X∈F, a∉X) →
    (F.card:ℝ) ≤ (n-1).choose d - c*(n:ℝ)^(d-s)

end
end SmallVC
