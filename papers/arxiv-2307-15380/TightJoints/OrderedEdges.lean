import TightJoints.VertexEntropy
import Mathlib.Data.Fintype.Perm

namespace TightJoints.Multiplicity
open Finset Real
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [Fintype I]
variable (G : Finset (Finset V)) (kind : V → I) (m : I → ℕ)

def block (e : G) (i : I) := e.val.filter (fun v => kind v=i)
abbrev Slots := (i : I) × Fin (m i)
abbrev Orders (e : G) := ∀ i, Fin (m i) ≃ ↥(block G kind e i)
abbrev OrderedEdge := (e : G) × Orders G kind m e

def word (w : OrderedEdge G kind m) (j : Slots m) : V := (w.2 j.1 j.2).val

omit [Fintype I] [Fintype V] in
theorem word_kind (w : OrderedEdge G kind m) (j : Slots m) : kind (word G kind m w j)=j.1 :=
  (mem_filter.mp (w.2 j.1 j.2).property).2

omit [Fintype I] [Fintype V] in
theorem slot_injective (w : OrderedEdge G kind m) : Function.Injective (word G kind m w) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have same : i=j := (word_kind G kind m w ⟨i,a⟩).symm.trans
    ((congrArg kind eq).trans (word_kind G kind m w ⟨j,b⟩))
  subst j
  have same' := (w.2 i).injective (Subtype.ext eq)
  exact congrArg (fun c => (⟨i,c⟩ : Slots m)) same'

omit [Fintype V] in
theorem word_image (w : OrderedEdge G kind m) : univ.image (word G kind m w)=w.1.val := by
  ext v
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp (w.2 j.1 j.2).property).1
  · intro h
    let b : block G kind w.1 (kind v) := ⟨v,mem_filter.mpr ⟨h,rfl⟩⟩
    exact mem_image.mpr ⟨⟨kind v,(w.2 (kind v)).symm b⟩,mem_univ _,congrArg Subtype.val
      ((w.2 (kind v)).apply_symm_apply b)⟩

omit [Fintype V] in
theorem word_injective : Function.Injective (word G kind m) := by
  rintro ⟨e,a⟩ ⟨f,b⟩ eq
  have image_eq := congrArg (fun h : Slots m→V => univ.image h) eq
  have edge : e=f := Subtype.ext ((word_image G kind m ⟨e,a⟩).symm.trans
    (image_eq.trans (word_image G kind m ⟨f,b⟩)))
  subst f
  have ord : a=b := by
    funext i
    exact Equiv.ext fun j => Subtype.ext (congrFun eq ⟨i,j⟩)
  cases ord
  rfl

omit [Fintype V] in
theorem sum_word (w : OrderedEdge G kind m) (f : V → ℝ) :
    (∑ j, f (word G kind m w j)) = ∑ v∈w.1.val,f v := by
  rw [←word_image G kind m w,sum_image (fun _ _ _ _ h => slot_injective G kind m w h)]

omit [Fintype V] in
theorem order_count (uniform : ∀ e i,(block G kind e i).card=m i) (e : G) :
    Fintype.card (Orders G kind m e)=∏ i,(m i).factorial := by
  rw [Fintype.card_pi]
  apply prod_congr rfl
  intro i _
  rw [Fintype.card_equiv ((block G kind e i).equivFinOfCardEq (uniform e i)).symm,Fintype.card_fin]

omit [Fintype V] in
theorem ordered_count (uniform : ∀ e i,(block G kind e i).card=m i) :
    Fintype.card (OrderedEdge G kind m)=G.card*(∏ i,(m i).factorial) := by
  simp [OrderedEdge,Fintype.card_sigma,order_count G kind m uniform]

omit [Fintype I] in
theorem marginal_class (uniform : ∀ e i,(block G kind e i).card=m i)
    (i : I) {μ : G→ℝ} (prob : μ∈stdSimplex ℝ G) :
    (∑ v∈univ.filter (fun v => kind v=i),marginal G μ v)=m i := by
  simp only [marginal]
  rw [sum_comm]
  have eq (e : G) : (univ.filter (fun v => kind v=i)).filter (·∈e.val)=block G kind e i := by
    ext v; simp [block,and_comm]
  simp only [←sum_filter,sum_const,eq,uniform,nsmul_eq_mul,←mul_sum,prob.2,mul_one]

end
end TightJoints.Multiplicity
