import BrownErdosSos.TripleInduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace BrownErdosSos.Triple
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {S : Seed V 3 2} {core : Finset V} {l : ℕ}

/-- Definition 3.19. Stage j carries the seed denoted S_(j+1) in the paper. -/
structure Stage (level : ℕ) where
  V : Type
  finite : Fintype V
  seed : @Seed V finite 3 2
  core : Finset V
  properties : @Properties V finite seed core level

attribute [instance] Stage.finite

def stage : (j : ℕ) → Stage (j+1)
  | 0 => ⟨Fin 9,inferInstance,initial,core0,initial_properties⟩
  | j+1 =>
    let P := stage j
    ⟨Next P.seed,inferInstance,grow P.seed,liftSet P.seed P.core,grow_properties P.properties (by omega)⟩

theorem positive_pairs (S : Seed V 3 2) : 0<S.J.card := by
  obtain ⟨e,he⟩ := S.nonemptyE
  have avail : 2≤e.card := (S.uniformE e he) ▸ (by decide : 2≤3)
  obtain ⟨p,inc,pc⟩ := exists_subset_card_eq avail
  exact card_pos.mpr ⟨p,S.reserved (mem_biUnion.mpr ⟨e,he,mem_powersetCard.mpr ⟨inc,pc⟩⟩)⟩

theorem ratio_formula (h : Properties S core l) :
    S.ratio=1/3+1/(S.J.card:ℝ) ∧ (1:ℝ)/3<S.ratio := by
  have count : 3*(S.E.card:ℝ)=(S.J.card:ℝ)+3 := by exact_mod_cast h.count
  have pos : (0:ℝ)<S.J.card := by exact_mod_cast positive_pairs S
  have eq : S.ratio=1/3+1/(S.J.card:ℝ) := by
    unfold Seed.ratio
    field_simp
    linarith
  exact ⟨eq,by rw [eq]; linarith [one_div_pos.mpr pos]⟩

theorem sparse_all (h : Properties S core l) {j : ℕ} (pos : 1≤j) : Free S.E (j+1) j := by
  intro B sub card
  have bound := h.sparse B sub (card_pos.mp (by omega))
  omega

theorem delay_girth (h : Properties S core l) : GirthAbove S (2*l) := by
  intro p pc out
  apply (lt_mu_iff ..).mpr
  intro B sub tight inc
  exact h.delay B sub tight p inc pc out

/-- All four assertions of Proposition 3.20 for every positive level. -/
theorem proposition3_20 (j : ℕ) :
    let A := stage j
    (A.seed.ratio=1/3+1/(A.seed.J.card:ℝ) ∧ (1:ℝ)/3<A.seed.ratio) ∧
    (∀m,1≤m→Free A.seed.E (m+1) m) ∧
    (∀ B⊆A.seed.E,(vertices B).card≤B.card+2→2<B.card→A.core∈B ∧ Odd B.card) ∧
    GirthAbove A.seed (2*(j+1)) := by
  intro A
  refine ⟨ratio_formula A.properties,fun _ pos=>sparse_all A.properties pos,?_,delay_girth A.properties⟩
  intro B sub small many
  exact A.properties.parity B sub ⟨card_pos.mp (by omega),by simpa using small⟩ many

theorem strict_even (h : Properties S core l) {k : ℕ} (large : 4≤k) (even : Even k) :
    StrictFree S.E (3-2) 2 k := by
  constructor
  · intro B sub size
    by_contra! small
    have odd := (h.parity B sub ⟨card_pos.mp (by omega),by simpa [size] using small⟩ (by omega)).2
    exact (Nat.not_even_iff_odd.mpr (size ▸ odd)) even
  · intro j low _
    rw [show (3-2)*j+2-1=j+1 by omega]
    exact sparse_all h (by omega)

/-- Pick exactly ceil(k/4), which ensures 2l+1>k/2. -/
theorem seed_for_even {k : ℕ} (large : 4≤k) (even : Even k) :
    ∃ A : Stage ((k+3)/4), StrictFree A.seed.E (3-2) 2 k ∧ GirthAbove A.seed (k/2) ∧
      (1:ℝ)/3<A.seed.ratio := by
  let j := (k+3)/4-1
  have eq : j+1=(k+3)/4 := by dsimp [j]; omega
  let A : Stage ((k+3)/4) := eq ▸ stage j
  letI : Fintype A.V := A.finite
  refine ⟨A,@strict_even A.V A.finite A.seed A.core _ A.properties k large even,?_,
    (@ratio_formula A.V A.finite A.seed A.core _ A.properties).2⟩
  intro p pc out
  exact lt_of_le_of_lt (by exact_mod_cast (show k/2≤2*((k+3)/4) by omega)) (@delay_girth A.V A.finite A.seed A.core _ A.properties p pc out)

end
end BrownErdosSos.Triple
