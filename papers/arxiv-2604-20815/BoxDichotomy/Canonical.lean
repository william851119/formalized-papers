import BoxDichotomy.Basic

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
variable {P D E : Type*} {V : P→Type*}

def canonical [Fintype P] (i : P) : Finset P := univ.erase i

/-- In the canonical configuration the fixed coordinates separate the labels in each part. -/
def Separated [Fintype P] (B : Family P V) := HasDirections B canonical ∧
  ∀ i,Function.Injective (fun v=>(B i v).lo i)

def Restricted [Fintype P] (B : Family P V) (last : P) :=
  Separated B ∧ ∀ v : (i : {i : P // i≠last})→V i.val, ∃ x,∀ i,(B i.val (v i)).Contains x

/-- Case 2 of the proof of Theorem 3.1. Each coordinate is missing in a unique part,
and two different coordinates cannot be missing in the same part. -/
theorem canonical_coordinates [Nonempty P] [Nontrivial D] (F : P→Finset D) (nc : ¬TwoCoherent F)
    (unique : ∀ (a : D) (i j : P),a∉F i→a∉F j→i=j) :
    ∃ owner : D ↪ P, ∀ i a,a∈F i ↔ owner a≠i := by
  classical
  have missing (a : D) : ∃ i,a∉F i := by
    by_contra! all
    obtain ⟨b,ne⟩ := exists_ne a
    by_cases h : ∃k,b∉F k
    · obtain ⟨k,hk⟩ := h
      exact nc ⟨k,a,b,ne.symm,fun i diff=>⟨all i,by
        by_contra bad
        exact diff (unique b i k bad hk)⟩⟩
    · push Not at h
      exact nc ⟨Classical.arbitrary P,a,b,ne.symm,fun i _=>⟨all i,h i⟩⟩
  let f (a : D) := (missing a).choose
  have absent (a : D) : a∉F (f a) := (missing a).choose_spec
  have dir (i : P) (a : D) : a∈F i ↔ f a≠i := by
    constructor
    · exact fun ha eq=>absent a (eq ▸ ha)
    · intro ne
      by_contra bad
      exact ne (unique a _ _ (absent a) bad)
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    exact nc ⟨f a,a,b,ne,fun i hi=>⟨(dir i a).mpr hi.symm,(dir i b).mpr (eq ▸ hi.symm)⟩⟩
  exact ⟨⟨f,inj⟩,dir⟩

def extendPoint (f : D ↪ E) (x : D→ℝ) (k : E) :=
  if h : ∃ a,f a=k then x h.choose else 0

theorem extendPoint_image (f : D ↪ E) (x : D→ℝ) (a : D) : extendPoint f x (f a)=x a := by
  have h : ∃ b,f b=f a := ⟨a,rfl⟩
  simp only [extendPoint,dif_pos h,f.injective h.choose_spec]

/-- Embed in one coordinate per part, thickening each additional coordinate
except the fixed coordinate of the current part. -/
def completeBox (f : D ↪ P) (i : P) (b : Box D) : Box P where
  lo := extendPoint f b.lo
  hi k := if h : ∃ a,f a=k then b.hi h.choose else if k=i then 0 else 1
  valid k := by
    by_cases h : ∃ a,f a=k
    · simpa only [extendPoint,dif_pos h] using b.valid h.choose
    · simp only [extendPoint,dif_neg h]
      split <;> norm_num

@[simp] theorem completeBox_hi_image (f : D ↪ P) (i : P) (b : Box D) (a : D) :
    (completeBox f i b).hi (f a)=b.hi a := by
  have h : ∃ u,f u=f a := ⟨a,rfl⟩
  simp only [completeBox,dif_pos h,f.injective h.choose_spec]

theorem completeBox_dir [Fintype D] [Fintype P] (f : D ↪ P) (i : P) (b : Box D)
    (dir : ∀ a,a∈b.directions ↔ f a≠i) : (completeBox f i b).directions=canonical i := by
  ext k
  by_cases h : ∃ a,f a=k
  · obtain ⟨a,rfl⟩ := h
    simp only [Box.mem_directions,completeBox_hi_image,canonical,mem_erase,mem_univ,and_true]
    change extendPoint f b.lo (f a)<b.hi a ↔ _
    simpa only [extendPoint_image,←Box.mem_directions] using dir a
  · by_cases eq : k=i
    · subst k; simp [completeBox,extendPoint,canonical,h]
    · simp [completeBox,extendPoint,canonical,h,eq]

theorem completeBox_edge (f : D ↪ P) (B : Family D V) (v : ∀i,V i) :
    Edge (fun i u=>completeBox f i (B i u)) v ↔ Edge B v := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun a=>x (f a),fun i a=>?_⟩
    simpa only [completeBox_hi_image,show (completeBox f i (B i (v i))).lo=extendPoint f (B i (v i)).lo from rfl,
      extendPoint_image] using h i (f a)
  · rintro ⟨x,h⟩
    refine ⟨extendPoint f x,fun i k=>?_⟩
    by_cases hit : ∃ a,f a=k
    · obtain ⟨a,rfl⟩ := hit
      simpa only [completeBox_hi_image,show (completeBox f i (B i (v i))).lo=extendPoint f (B i (v i)).lo from rfl,
        extendPoint_image] using h i a
    · simp only [completeBox,extendPoint,dif_neg hit,le_refl,true_and]
      split <;> norm_num

end
end BoxDichotomy
