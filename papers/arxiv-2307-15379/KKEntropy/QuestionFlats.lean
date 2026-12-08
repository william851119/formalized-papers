import KKEntropy.ProjectedFlats
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace KKEntropy.Questions
open Finset Higher.Induced
open scoped Classical
noncomputable section

/-- The joint condition for three chosen affine flats: at every point their
directions together contain a full independent basis of the ambient space. -/
structure ThreeFlatConfiguration (P L : Type*) (r : ℕ) where
  point : P → Fin r → ℝ
  distinct : Function.Injective point
  flat : L → AffineSubspace ℝ (Fin r → ℝ)
  pick : P → Fin 3 → L
  incident : ∀ p i,point p ∈ flat (pick p i)
  transverse : ∀ p,∃ b : Module.Basis (Fin r) ℝ (Fin r→ℝ),
    ∀ j, ∃ i,b j∈(flat (pick p i)).direction

variable {V L : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {A : Finset (Finset V)}

theorem induced_three (hr : 0<r) (u : ∀ D∈A,D.card=r) (E : L → Finset V)
    (F : A → Fin 3 → L) (sub : ∀ D i, E (F D i)⊆D.val)
    (covers : ∀ D v, v∈D.val → ∃ i,v∉E (F D i)) :
    ∃ C : ThreeFlatConfiguration A L r, C.pick=F ∧
      ∀ l,Module.finrank ℝ (C.flat l).direction=r-(E l).card := by
  let e := parameters V
  let N := evaluationNodes e r
  refine ⟨
    { point := fun D j => (point e D.val).eval (N.node j)
      distinct := fun _ _ eq => Subtype.ext (N.separates ⟨0,hr⟩ (congrFun eq ⟨0,hr⟩))
      flat := fun l => vertexFlat N (E l)
      pick := F
      incident := fun D i => point_mem_flat N (u D.val D.property) (sub D i)
      transverse := ?_ },rfl,fun l => flat_dimension N hr (E l)⟩
  intro D
  let v := (Fintype.equivFinOfCardEq (show Fintype.card ↥D.val=r by simpa using u D D.property)).symm
  have independent := projected_independent N D.val D.val (by rfl) v
  let b := basisOfLinearIndependentOfCardEqFinrank' _ independent (by simp)
  refine ⟨b,fun j => ?_⟩
  obtain ⟨i,ne⟩ := covers D _ (v j).property
  refine ⟨i,?_⟩
  have eq : ⇑b = (fun l h => (point e (D.val.erase (v l).val)).eval (N.node h)) :=
    coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  rw [congrFun eq j]
  exact deletion_mem_direction N (u D.val D.property) (sub D i) (mem_sdiff.mpr ⟨(v j).property,ne⟩)

theorem question5_1_configuration (H : Finset (Finset V)) (u : ∀ E∈H,E.card=4) :
    ∃ C : ThreeFlatConfiguration (sixSets H) H 6,
      ∀ l,Module.finrank ℝ (C.flat l).direction=2 := by
  have witnesses (D : sixSets H) : ∃ f : Fin 3→H, (∀ i,(f i).val⊆D.val) ∧
      ∀ v∈D.val, ∃ i,v∉(f i).val := by
    obtain ⟨A,a,B,b,C,c,sA,sB,sC,_,_,_,eq⟩ := (goodSix_iff H D.val).mp (mem_filter.mp D.property).2
    refine ⟨![⟨A,a⟩,⟨B,b⟩,⟨C,c⟩],fun i => by fin_cases i <;> assumption,?_⟩
    intro v hv
    rw [←eq] at hv
    rcases mem_union.mp hv with ab|hc
    · rcases mem_union.mp ab with ha|hb
      · exact ⟨0,(mem_sdiff.mp ha).2⟩
      · exact ⟨1,(mem_sdiff.mp hb).2⟩
    · exact ⟨2,(mem_sdiff.mp hc).2⟩
  choose f sub cov using witnesses
  obtain ⟨C,_,rank⟩ := induced_three (r:=6) (by decide)
    (fun _ h => mem_powersetCard_univ.mp (mem_filter.mp h).1) Subtype.val f sub cov
  exact ⟨C,fun l => by rw [rank,u l l.property]⟩

theorem question5_2_configuration (E₂ E₃ : Finset (Finset V))
    (u₂ : ∀ E∈E₂,E.card=2) (u₃ : ∀ E∈E₃,E.card=3) :
    ∃ C : ThreeFlatConfiguration (fourSets E₂ E₃) (Sum ↥E₂ ↥E₃) 4,
      (∀ p, (C.pick p 0).isLeft ∧ (C.pick p 1).isRight ∧ (C.pick p 2).isRight) ∧
      (∀ l : E₂,Module.finrank ℝ (C.flat (.inl l)).direction=2) ∧
      (∀ l : E₃,Module.finrank ℝ (C.flat (.inr l)).direction=1) := by
  let E : Sum ↥E₂ ↥E₃ → Finset V := Sum.elim Subtype.val Subtype.val
  have witnesses (D : fourSets E₂ E₃) : ∃ f : Fin 3 → Sum ↥E₂ ↥E₃,
      (f 0).isLeft ∧ (f 1).isRight ∧ (f 2).isRight ∧ (∀ i,E (f i)⊆D.val) ∧
        ∀ v∈D.val,∃ i,v∉E (f i) := by
    have hp := (mem_filter.mp D.property).2
    simp only [goodFour,decide_eq_true_eq] at hp
    obtain ⟨P,hP,sp,he⟩ := hp
    obtain ⟨x,y,_,xy⟩ := card_eq_two.mp (u₂ P hP)
    have hx : x∈P := xy ▸ mem_insert_self ..
    have hy : y∈P := xy ▸ (by simp)
    refine ⟨![.inl ⟨P,hP⟩,.inr ⟨D.val.erase x,he _ hx⟩,.inr ⟨D.val.erase y,he _ hy⟩],
      rfl,rfl,rfl,fun i => by fin_cases i; exact sp; exact erase_subset ..; exact erase_subset ..,?_⟩
    intro v _
    by_cases h : v∈P
    · rw [xy,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact ⟨1,notMem_erase v D.val⟩
      · exact ⟨2,notMem_erase v D.val⟩
    · exact ⟨0,h⟩
  choose f left r1 r2 sub cov using witnesses
  obtain ⟨C,eq,rank⟩ := induced_three (r:=4) (by decide)
    (fun _ h => mem_powersetCard_univ.mp (mem_filter.mp h).1) E f sub cov
  exact ⟨C,fun D => eq ▸ ⟨left D,r1 D,r2 D⟩,fun l => by simpa [E,u₂ l l.property] using rank (.inl l),
    fun l => by simpa [E,u₃ l l.property] using rank (.inr l)⟩

end
end KKEntropy.Questions
