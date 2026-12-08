import KKEntropy.FlatCountsSeparator
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace KKEntropy.Questions.FlatCounts.Jets
open Kakeya MvPolynomial Module Finset Submodule
open scoped Classical
noncomputable section
variable {K P : Type*} [Field K] [DecidableEq P] {k : ℕ}

private theorem exists_kept (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ) :
    ∃ S : Finset (Exponent k), (∀ a∈S,a.degree=v p) ∧ S.card=increment x n v p ∧
      ∀ f : Space K k n, (∀q,Vanishes (v q) (x q) f.val) →
        (∀ a∈S,eval (x p) (hasse a f.val)=0) → Vanishes (v p+1) (x p) f.val := by
  let I := ↥(boundedExponents k (v p))
  let R := (layer x v p n).range
  let ev (i : I) : Module.Dual K R := (LinearMap.proj i).comp R.subtype
  obtain ⟨κ,u,inj,equal,ind⟩ := exists_linearIndependent' K ev
  letI : Finite κ := Finite.of_injective u inj
  letI : Fintype κ := Fintype.ofFinite κ
  let index (j : κ) := (u j).val
  have index_inj : Function.Injective index := Subtype.val_injective.comp inj
  let S := univ.image index
  have all (z : R) (zero : ∀ j,ev (u j) z=0) : z=0 := by
    apply Subtype.ext
    funext i
    have van (h : Module.Dual K R) (mem : h∈span K (Set.range (ev ∘ u))) : h z=0 := by
      induction mem using Submodule.span_induction with
      | mem h mem => obtain ⟨j,rfl⟩ := mem; exact zero j
      | zero => rfl
      | add f g _ _ hf hg => simp [hf,hg]
      | smul r f _ hf => simp [hf]
    apply van (ev i)
    rw [equal]
    exact subset_span (Set.mem_range_self i)
  have size : S.card=finrank K R := by
    rw [show S.card=Fintype.card κ from by simp [S,card_image_of_injective _ index_inj]]
    apply le_antisymm
    · rw [←Subspace.dual_finrank_eq (K:=K) (V:=R)]
      exact ind.fintype_card_le_finrank
    · let proj : R→ₗ[K](κ→K) := LinearMap.pi fun j => ev (u j)
      have hi : Function.Injective proj := (injective_iff_map_eq_zero _).mpr (fun z hz => all z (fun j => congrFun hz j))
      simpa only [finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hi
  refine ⟨S,?_,size.trans (layer_rank x v p n),?_⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    apply le_antisymm (mem_boundedExponents.mp (u j).property)
    by_contra! low
    have vanish : ev (u j)=0 := by
      ext z
      obtain ⟨g,hg⟩ := z.property
      change z.val (u j)=0
      rw [←hg,layer_at]
      exact g.property p _ low
    exact ind.ne_zero j vanish
  · intro f hf chosen a low
    let z : R := ⟨layer x v p n ⟨f,hf⟩,⟨⟨f,hf⟩,rfl⟩⟩
    have zero : z=0 := all z fun j => by
      change layer x v p n ⟨f,hf⟩ (u j)=0
      rw [layer_at]
      exact chosen _ (mem_image_of_mem index (mem_univ j))
    let i : I := ⟨a,mem_boundedExponents.mpr (by omega)⟩
    simpa [z,layer_at,i] using congrArg (fun y : R => y.val i) zero

/-- A choice of actual Taylor coefficients spanning the new order layer
on the residual space at a point of a flat. -/
def kept (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ) : Finset (Exponent k) :=
  (exists_kept x v p n).choose

theorem kept_degree (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ) {a : Exponent k}
    (h : a∈kept x v p n) : a.degree=v p :=
  (exists_kept x v p n).choose_spec.1 a h

theorem card_kept (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ) :
    (kept x v p n).card=increment x n v p :=
  (exists_kept x v p n).choose_spec.2.1

theorem kept_detect (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ) (f : Space K k n)
    (orders : ∀q,Vanishes (v q) (x q) f.val)
    (zero : ∀ a∈kept x v p n,eval (x p) (hasse a f.val)=0) :
    Vanishes (v p+1) (x p) f.val :=
  (exists_kept x v p n).choose_spec.2.2 f orders zero

end
end KKEntropy.Questions.FlatCounts.Jets
