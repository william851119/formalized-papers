import VertexMinor.QuadraticBound
import EvenDegeneracy.Random.Product
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace VertexMinor.Bipartite
open EvenDegeneracy.Random Finset Submodule Module CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A basis of the restrictions of the coordinate functionals distinguishes the
points of a subspace. At most its dimension many coordinates are needed. -/
private theorem distinguishing (V : Submodule Bit (I→Bit)) : ∃ C : Finset I,
    C.card≤finrank Bit V ∧ ∀x y:V,(∀i∈C,x.val i=y.val i)→x=y := by
  let ev (i : I) := (LinearMap.proj (R:=Bit) (φ:=fun _:I=>Bit) i).comp V.subtype
  obtain ⟨κ,a,inj,span_eq,ind⟩ := exists_linearIndependent' Bit ev
  letI : Finite κ := Finite.of_injective a inj
  letI : Fintype κ := Fintype.ofFinite κ
  let C := (univ:Finset κ).image a
  refine ⟨C,?_,?_⟩
  · rw [show C.card=Fintype.card κ by simp [C,card_image_of_injective _ inj],←Subspace.dual_finrank_eq]
    exact ind.fintype_card_le_finrank
  · intro x y eq
    apply Subtype.ext
    funext i
    have mem : ev i∈span Bit (Set.range (ev ∘ a)) := by rw [span_eq]; exact subset_span (Set.mem_range_self i)
    have equal (g : Module.Dual Bit V) (hg : g∈span Bit (Set.range (ev ∘ a))) : g x=g y := by
      induction hg using span_induction with
      | mem f hf =>
        obtain ⟨j,rfl⟩ := hf
        exact eq _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
      | zero => rfl
      | add _ _ _ _ hi hj => simp [hi,hj]
      | smul _ _ _ hi => simp [hi]
    exact equal (ev i) mem

theorem bitMass_upper {p : ℝ} (b : Bit) : bitMass p b≤1-pStar p := by
  have l := min_le_left p (1-p)
  have r := min_le_right p (1-p)
  unfold bitMass pStar
  split <;> linarith

theorem subspace_probability {p : ℝ} (hp : 0≤p) (hq : p≤1) (V : Submodule Bit (I→Bit)) :
    prob (iidBits p hp hq I) (fun x=>x∈V) ≤ (1-pStar p)^(Fintype.card I-finrank Bit V) := by
  obtain ⟨C,card,inj⟩ := distinguishing V
  let T := Cᶜ
  let inner := iidBits p hp hq (↥T)
  let outer := iidBits p hp hq {i : I // i∉T}
  have half₀ : 0≤1-pStar p := by dsimp [pStar]; linarith [min_le_left p (1-p)]
  have half₁ : 1-pStar p≤1 := by have h : 0≤pStar p := le_min hp (by linarith); linarith
  have mass (u) : inner.mass u ≤ (1-pStar p)^T.card := by
    calc
      _ ≤ ∏_ : ↥T, (1-pStar p) := prod_le_prod (fun i _=>by unfold bitMass; split <;> linarith)
        (fun _ _=>bitMass_upper _)
      _ = _ := by simp
  have only (v : {i : I // i∉T}→Bit) (u z : ↥T→Bit)
      (hu : merge T u v∈V) (hz : merge T z v∈V) : u=z := by
    have eq : (⟨merge T u v,hu⟩ : V)=⟨merge T z v,hz⟩ := inj _ _ (fun i hi=>by
      have off : i∉T := by simpa [T] using hi
      simp [merge,off])
    funext i
    exact (merge_inside T u v i).symm.trans ((congrFun (congrArg Subtype.val eq) i).trans (merge_inside T z v i))
  have conditional (v) : (∑u,inner.mass u*(if merge T u v∈V then 1 else 0))≤(1-pStar p)^T.card := by
    by_cases hit : ∃u,merge T u v∈V
    · obtain ⟨z,hz⟩ := hit
      have iff (u) : merge T u v∈V ↔ u=z := ⟨fun h=>only v u z h hz,fun eq=>eq ▸ hz⟩
      simpa only [iff,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] using mass z
    · push Not at hit
      simpa [hit] using pow_nonneg half₀ T.card
  rw [prob_indicator,iid_split p hp hq T]
  calc
    _ ≤ ∑v,outer.mass v*(1-pStar p)^T.card :=
      sum_le_sum fun v _=>mul_le_mul_of_nonneg_left (conditional v) (outer.nonneg v)
    _ = (1-pStar p)^T.card := by rw [←sum_mul,outer.total,one_mul]
    _ ≤ _ := by
      apply pow_le_pow_of_le_one half₀ half₁
      simp only [T,card_compl]
      omega
end
end VertexMinor.Bipartite
