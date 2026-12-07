import CliquePowers.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm

namespace CliquePowers
open Finset Real
noncomputable section
variable {V : Type*}

/-- An ordered member of a family is the chosen member together with a
bijection from the positions onto its vertices. -/
abbrev Ordered (F : Finset (Finset V)) (t : ℕ) := Σ S : ↥F, Fin t ≃ ↥S.val

namespace Ordered
variable {F : Finset (Finset V)} {t : ℕ}

def tuple (w : Ordered F t) (i : Fin t) : V := (w.2 i).val

theorem tuple_injective (w : Ordered F t) : Function.Injective (tuple w) :=
  Subtype.val_injective.comp w.2.injective

theorem vertices [DecidableEq V] (w : Ordered F t) : univ.image (tuple w)=w.1.val := by
  ext v
  constructor
  · intro h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact (w.2 i).property
  · intro h; exact mem_image.mpr ⟨w.2.symm ⟨v,h⟩,mem_univ _,by simp [tuple]⟩

theorem tuple_distinguishes : Function.Injective (tuple (F:=F) (t:=t)) := by
  classical
  rintro ⟨S,a⟩ ⟨T,b⟩ eq
  have same : S.val=T.val := (vertices ⟨S,a⟩).symm.trans ((congrArg (univ.image ·) eq).trans (vertices ⟨T,b⟩))
  obtain rfl : S=T := Subtype.ext same
  have : a=b := Equiv.ext (fun i => Subtype.ext (congrFun eq i))
  cases this; rfl

theorem card [DecidableEq V] (h : Uniform F t) : Fintype.card (Ordered F t)=t.factorial*F.card := by
  classical
  change Fintype.card (Σ S : ↥F, Fin t ≃ ↥S.val)=_
  rw [Fintype.card_sigma]
  have count (S : ↥F) : Fintype.card (Fin t ≃ ↥S.val)=t.factorial := by
    rw [Fintype.card_equiv (S.val.equivFinOfCardEq (h _ S.property)).symm,Fintype.card_fin]
  simp [count,Nat.mul_comm]

theorem inhabited (Fne : F.Nonempty) (uniform : Uniform F t) : Nonempty (Ordered F t) := by
  obtain ⟨S,hs⟩ := Fne
  exact ⟨⟨⟨S,hs⟩,(S.equivFinOfCardEq (uniform S hs)).symm⟩⟩

variable [Fintype V] [DecidableEq V]

abbrev all (V : Type*) [Fintype V] [DecidableEq V] (s : ℕ) :=
  Ordered ((univ : Finset V).powersetCard s) s

def ofEmbedding {m : ℕ} (f : Fin m ↪ V) : all V m := by
  classical
  let A := univ.image f
  have hA : A∈(univ : Finset V).powersetCard m := mem_powersetCard.mpr
    ⟨subset_univ _, by simp [A,card_image_of_injective _ f.injective]⟩
  refine ⟨⟨A,hA⟩,Equiv.ofBijective (fun i => (⟨f i,mem_image_of_mem _ (mem_univ _)⟩: ↥A)) ?_⟩
  constructor
  · intro i j h; exact f.injective (congrArg Subtype.val h)
  · rintro ⟨v,hv⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨i,rfl⟩

@[simp] theorem tuple_ofEmbedding {m : ℕ} (f : Fin m ↪ V) (i : Fin m) :
    tuple (ofEmbedding f) i=f i := rfl

/-- An ordered segment of positions, keeping its natural order. -/
def segment (w : Ordered F t) (a k : ℕ) (bound : a+k≤t) : all V k :=
  ofEmbedding ⟨fun i => tuple w ⟨a+i.val,by omega⟩,fun i j eq =>
    Fin.ext (by have h := congrArg Fin.val (tuple_injective w eq); dsimp at h; omega)⟩

@[simp] theorem segment_val (w : Ordered F t) (a k : ℕ) (bound : a+k≤t) (i : Fin k) :
    tuple (segment w a k bound) i=tuple w ⟨a+i.val,by omega⟩ := rfl

theorem segment_subset (w : Ordered F t) (a k : ℕ) (bound : a+k≤t) :
    (segment w a k bound).1.val ⊆ w.1.val := by
  rw [←vertices (segment w a k bound)]
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (w.2 ⟨a+i.val,by omega⟩).property

theorem segments_disjoint (w : Ordered F t) {j r : ℕ} (hj : j≤r) (hr : r≤t) :
    Disjoint (segment w 0 j (by omega)).1.val (segment w j (r-j) (by omega)).1.val := by
  classical
  apply Finset.disjoint_left.mpr
  intro v h1 h2
  rw [←vertices] at h1 h2
  obtain ⟨a,_,rfl⟩ := mem_image.mp h1
  obtain ⟨b,_,e⟩ := mem_image.mp h2
  have eq := congrArg Fin.val (tuple_injective w e)
  dsimp at eq
  omega

omit [Fintype V] in
theorem sum_over_members {M : Type*} [AddCommMonoid M] (h : Uniform F t) (f : Finset V→M) :
    ∑ w : Ordered F t, f w.1.val = t.factorial • ∑ S∈F,f S := by
  classical
  rw [Fintype.sum_sigma]
  have count (S : ↥F) : Fintype.card (Fin t ≃ ↥S.val) = t.factorial := by
    rw [Fintype.card_equiv (S.val.equivFinOfCardEq (h _ S.property)).symm,Fintype.card_fin]
  simp only [sum_const,card_univ,count]
  rw [←Finset.smul_sum,Finset.sum_coe_sort F f]

def liftFamily {F' : Finset (Finset V)} (sub : F⊆F') : Ordered F t ↪ Ordered F' t where
  toFun w := ⟨⟨w.1.val,sub w.1.property⟩,w.2⟩
  inj' := fun _ _ e => tuple_distinguishes (congrArg (tuple (F:=F') (t:=t)) e)

omit [Fintype V] in
theorem liftFamily_mem {F' : Finset (Finset V)} (sub : F⊆F') (w : Ordered F' t) :
    w∈univ.map (liftFamily (t:=t) sub) ↔ w.1.val∈F := by
  constructor
  · intro h; obtain ⟨v,_,rfl⟩ := mem_map.mp h; exact v.1.property
  · intro h; exact mem_map.mpr ⟨⟨⟨_,h⟩,w.2⟩,mem_univ _,rfl⟩

end Ordered
end
end CliquePowers
