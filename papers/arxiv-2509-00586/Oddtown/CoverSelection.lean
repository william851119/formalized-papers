import Oddtown.CoverVolume

namespace Oddtown
open Finset Matrix
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J : Type*} [Fintype I] [Fintype J]

def admissibleOn (L : Matrix I J (ZMod p)) (T : Finset J) (σ : ℝ) : Prop :=
  ∀ ξ : J→ZMod p, (∀ j∉T, ξ j=0) → ξ≠0 → σ<(energy L ξ : ℝ)

omit [Fintype I] in
private theorem supported_sum (L : Matrix I J (ZMod p)) (T : Finset J) (ξ : J→ZMod p)
    (support : ∀ j∉T, ξ j=0) (i : I) :
    L i ⬝ᵥ ξ = ∑ j∈T, L i j*ξ j :=
  (sum_subset (subset_univ T) (fun j _ outside => by rw [support j outside,mul_zero])).symm

theorem submatrix_admissible {L : Matrix I J (ZMod p)} {S : Finset J} {σ : ℝ}
    (good : admissibleOn L S σ) (T : Finset J) (sub : T⊆S) :
    Admissible (L.submatrix id (fun j : T => j.val)) σ := by
  intro ξ ne
  let η (j : J) : ZMod p := if h : j∈T then ξ ⟨j,h⟩ else 0
  have supported (j) (outside : j∉T) : η j=0 := by simp [η,outside]
  have nz : η≠0 := by
    intro zero
    apply ne
    funext j
    simpa [η,j.property] using congrFun zero j.val
  have eq (i : I) : L i ⬝ᵥ η = (L.submatrix id (fun j : T => j.val)) i ⬝ᵥ ξ := by
    rw [supported_sum _ _ _ supported,←T.sum_coe_sort]
    apply sum_congr rfl
    intro j _
    simp [η,j.property,Matrix.submatrix]
  simpa only [energy,eq] using good η (fun j out => supported j (fun h => out (sub h))) nz

/-- The maximal admissible set of columns gives an encoding of each
column by its coefficient, a linear combination of the selected columns,
and a short vector of centered representatives. -/
theorem maximal_cover (L : Matrix I J (ZMod p)) (distinct : Function.Injective L.col)
    {σ : ℝ} (pos : 0≤σ) :
    ∃ T : Finset J, admissibleOn L T σ ∧
      Fintype.card J ≤ p^(T.card+1)*(shortVectors I p σ).card := by
  let options := (univ : Finset (Finset J)).filter (admissibleOn L · σ)
  have start : ∅∈options := by
    refine mem_filter.mpr ⟨mem_univ _,fun ξ support ne => ?_⟩
    exact (ne (funext (fun j => support j (by simp)))).elim
  obtain ⟨T,mem,maximal⟩ := options.exists_max_image card ⟨∅,start⟩
  have good := (mem_filter.mp mem).2
  have represent (j : J) : ∃ (b : ZMod p) (a : T→ZMod p) (x : shortVectors I p σ),
      b≠0 ∧ ∀ i, L i j*b + (∑ k : T, L i k.val*a k) = x.val i := by
    by_cases chosen : j∈T
    · let k : T := ⟨j,chosen⟩
      have zero : (0 : I→ZMod p) ∈ shortVectors I p σ := by simpa [shortVectors] using pos
      refine ⟨1,fun y => if y=k then -1 else 0,⟨0,zero⟩,one_ne_zero,?_⟩
      intro i
      simp [mul_ite,k]
    · have bad : ¬admissibleOn L (insert j T) σ := by
        intro next
        have := maximal (insert j T) (mem_filter.mpr ⟨mem_univ _,next⟩)
        rw [card_insert_of_notMem chosen] at this
        omega
      simp only [admissibleOn,not_forall,not_lt] at bad
      obtain ⟨ξ,supp,nz,small⟩ := bad
      have leading : ξ j≠0 := by
        intro zero
        apply (not_lt_of_ge small) (good ξ ?_ nz)
        intro k absent
        by_cases eq : k=j
        · simpa [eq] using zero
        · exact supp k (by simp [eq,absent])
      let x (i : I) := L i ⬝ᵥ ξ
      have xsmall : x∈shortVectors I p σ := mem_filter.mpr ⟨mem_univ _,small⟩
      refine ⟨ξ j,fun k => ξ k.val,⟨x,xsmall⟩,leading,?_⟩
      intro i
      dsimp only [x]
      rw [T.sum_coe_sort (fun k => L i k*ξ k),supported_sum _ _ _ supp,sum_insert chosen]
  choose b a x nonzero eq using represent
  let code (j : J) : ZMod p × (T→ZMod p) × ↥(shortVectors I p σ) := ⟨b j,a j,x j⟩
  have injective : Function.Injective code := by
    intro j k same
    have eb : b j=b k := congrArg Prod.fst same
    have ea : a j=a k := congrArg (fun z => z.2.1) same
    have ex : x j=x k := congrArg (fun z => z.2.2) same
    apply distinct
    funext i
    have h := eq j i
    rw [eb,ea,ex,←eq k i] at h
    exact mul_right_cancel₀ (nonzero k) (add_right_cancel h)
  refine ⟨T,good,?_⟩
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,ZMod.card,pow_succ,
    mul_assoc,mul_comm,mul_left_comm] using Fintype.card_le_of_injective code injective

end
end Oddtown
