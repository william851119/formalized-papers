import TightJoints.SetTheory.Systems

namespace TightJoints.SetTheory
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- Replace each element by the copy chosen by its label. -/
def copySet (A : Finset V) (f : A→Fin n) : Finset (V×Fin n) :=
  univ.image fun a : A => (a.val,f a)

theorem mem_copySet (A : Finset V) (f : A→Fin n) (v : V) (t : Fin n) :
    (v,t)∈copySet A f ↔ ∃ h : v∈A,f ⟨v,h⟩=t := by
  constructor
  · intro mem
    obtain ⟨a,_,e⟩ := mem_image.mp mem
    obtain rfl : a.val=v := congrArg Prod.fst e
    exact ⟨a.property,congrArg Prod.snd e⟩
  · rintro ⟨h,rfl⟩
    exact mem_image_of_mem _ (mem_univ (⟨v,h⟩ : A))

theorem copySet_projects (A : Finset V) (f : A→Fin n) : (copySet A f).image Prod.fst=A := by
  ext v
  constructor
  · intro mem
    obtain ⟨⟨w,t⟩,inside,rfl⟩ := mem_image.mp mem
    exact ((mem_copySet A f w t).mp inside).choose
  · intro mem
    exact mem_image.mpr ⟨(v,f ⟨v,mem⟩),(mem_copySet ..).mpr ⟨mem,rfl⟩,rfl⟩

theorem copySet_card (A : Finset V) (f : A→Fin n) : (copySet A f).card=A.card := by
  rw [copySet,card_image_of_injective,card_univ,Fintype.card_coe]
  exact fun _ _ eq => Subtype.ext (congrArg Prod.fst eq)

theorem copySet_injective (A : Finset V) : Injective (copySet (n:=n) A) := by
  intro f g eq
  funext a
  have mem : (a.val,f a)∈copySet A g := eq ▸ mem_image_of_mem _ (mem_univ a)
  obtain ⟨_,h⟩ := (mem_copySet ..).mp mem
  exact h.symm

/-- All transversal copies of faces of a family in the n-fold blowup. -/
def blowup (n : ℕ) (A : Finset (Finset V)) : Finset (Finset (V×Fin n)) :=
  A.biUnion fun S => univ.image (copySet (n:=n) S)

theorem mem_blowup (A : Finset (Finset V)) (T : Finset (V×Fin n)) :
    T∈blowup n A ↔ ∃S∈A,∃ f : S→Fin n,copySet S f=T := by simp [blowup]

theorem blowup_card (A : Finset (Finset V)) {k : ℕ} (uniform : ∀S∈A,S.card=k) :
    (blowup n A).card=A.card*n^k := by
  rw [blowup,card_biUnion]
  · simp only [card_image_of_injective _ (copySet_injective _),card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_coe]
    simp [sum_congr rfl (fun S h => congrArg (n^·) (uniform S h))]
  · intro S _ T _ ne
    apply disjoint_left.mpr
    rintro D one two
    obtain ⟨f,_,rfl⟩ := mem_image.mp one
    obtain ⟨g,_,e⟩ := mem_image.mp two
    exact ne ((copySet_projects S f).symm.trans ((congrArg (image Prod.fst) e).symm.trans
      (copySet_projects T g)))

def restrictCopy {A B : Finset V} (sub : A⊆B) (f : B→Fin n) (a : A) := f ⟨a.val,sub a.property⟩

theorem copySet_subset {A B : Finset V} (sub : A⊆B) (f : B→Fin n) :
    copySet A (restrictCopy sub f) ⊆ copySet B f := by
  rintro ⟨v,t⟩ mem
  obtain ⟨h,rfl⟩ := (mem_copySet ..).mp mem
  exact (mem_copySet ..).mpr ⟨sub h,rfl⟩

private theorem mem_copySet_sdiff {A B : Finset V} (sub : A⊆B) (f : B→Fin n) {z : V×Fin n}
    (h : z∈copySet B f\copySet A (restrictCopy sub f)) : z.1∈B\A := by
  obtain ⟨v,t⟩ := z
  obtain ⟨inB,out⟩ := mem_sdiff.mp h
  obtain ⟨hv,rfl⟩ := (mem_copySet ..).mp inB
  exact mem_sdiff.mpr ⟨hv,fun inside => out ((mem_copySet ..).mpr ⟨inside,rfl⟩)⟩

theorem blowup_joint {r δ : ℕ} {k m : Fin r→ℕ} {F : Fin r→Finset (Finset V)} {P : Finset V}
    (joint : JointSet k m δ F P) (f : P→Fin n) :
    JointSet k m δ (fun i => blowup n (F i)) (copySet P f) := by
  obtain ⟨size,E,mem,dis⟩ := joint
  let g (a) := restrictCopy (mem a).2.1 f
  refine ⟨(copySet_card ..).trans size,fun a => copySet (E a) (g a),fun a => ?_,?_⟩
  · refine ⟨(mem_blowup ..).mpr ⟨E a,(mem a).1,g a,rfl⟩,copySet_subset (mem a).2.1 f,?_⟩
    rw [card_sdiff_of_subset (copySet_subset (mem a).2.1 f),copySet_card,copySet_card,
      ←card_sdiff_of_subset (mem a).2.1]
    exact (mem a).2.2
  · intro a b ne
    exact disjoint_left.mpr (fun _ ha hb => disjoint_left.mp (dis ne)
      (mem_copySet_sdiff (mem a).2.1 f ha) (mem_copySet_sdiff (mem b).2.1 f hb))

theorem blowup_system {r δ : ℕ} {k m : Fin r→ℕ} {F : Fin r→Finset (Finset V)}
    {A : Finset (Finset V)} (system : JointSystem k m δ A F) (n : ℕ) :
    JointSystem k m δ (blowup n A) (fun i => blowup n (F i)) := by
  constructor
  · intro i T h
    obtain ⟨S,mem,f,rfl⟩ := (mem_blowup ..).mp h
    exact (copySet_card ..).trans (system.1 i S mem)
  · intro T h
    obtain ⟨S,mem,f,rfl⟩ := (mem_blowup ..).mp h
    exact blowup_joint (system.2 S mem) f

theorem blowup_union (A B : Finset (Finset V)) : blowup n (A∪B)=blowup n A∪blowup n B :=
  union_biUnion ..

end
end TightJoints.SetTheory
