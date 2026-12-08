import BoxDichotomy.Incidence
import BoxDichotomy.SliceSize
import Mathlib.Data.Fintype.Sigma

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
variable {P D : Type*} {V : P→Type*}

abbrev Rem (c : D) := {j : D // j≠c}
def Box.proj (c : D) (b : Box D) : Box (Rem c) :=
  ⟨fun j=>b.lo j.val,fun j=>b.hi j.val,fun j=>b.valid j.val⟩
def cutDir [Fintype D] (c : D) (F : P→Finset D) (i : P) : Finset (Rem c) := univ.filter fun j=>j.val∈F i

/-- Claim 4.8. Deleting a coordinate cannot create two shared directions. -/
theorem claim4_8 [Fintype D] (c : D) (F : P→Finset D) (nc : ¬TwoCoherent F) : ¬ TwoCoherent (cutDir c F) := by
  rintro ⟨k,a,b,ne,h⟩
  apply nc
  refine ⟨k,a.val,b.val,fun eq=>ne (Subtype.ext eq),fun i diff=>?_⟩
  simpa only [cutDir,mem_filter,mem_univ,true_and] using h i diff

def InSlice (B : Family D V) (c : D) (s : ℝ) (i : P) (v : V i) :=
  (B i v).lo c≤s ∧ s≤(B i v).hi c

abbrev SliceLabels (B : Family D V) (c : D) (s : ℝ) (i : P) := {v : V i // InSlice B c s i v}

def slice (B : Family D V) (c : D) (s : ℝ) : Family (Rem c) (SliceLabels B c s) :=
  fun i v=>(B i v.val).proj c

theorem slice_dir [Fintype D] (B : Family D V) {F : P→Finset D} (dir : HasDirections B F) (c : D) (s : ℝ) :
    HasDirections (slice B c s) (cutDir c F) := by
  intro i v
  ext j
  simp only [Box.mem_directions,slice,Box.proj,cutDir,mem_filter,mem_univ,true_and]
  rw [←dir i v.val,Box.mem_directions]

theorem slice_edge (B : Family D V) (c : D) (s : ℝ) (v : ∀ i,SliceLabels B c s i) :
    Edge (slice B c s) v ↔ Edge B (fun i=>(v i).val) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun j=>if diff : j≠c then x ⟨j,diff⟩ else s,fun i j=>?_⟩
    by_cases eq : j=c
    · subst j; simpa [InSlice] using (v i).property
    · simpa only [slice,Box.proj,dif_pos eq] using h i ⟨j,eq⟩
  · rintro ⟨x,h⟩
    exact ⟨fun j=>x j.val,fun i j=>h i j.val⟩

theorem slice_free (B : Family D V) (c : D) (s : ℝ) (t : ℕ) (free : Free B t) : Free (slice B c s) t :=
  free_subfamily B _ (fun _=>Function.Embedding.subtype _) t free (fun v=>(slice_edge B c s v).mp)

theorem fixed_coord [Fintype D] (B : Family D V) {F : P→Finset D} (dir : HasDirections B F)
    {a : P} {c : D} (absent : c∉F a) (v : V a) : (B a v).hi c=(B a v).lo c := by
  apply le_antisymm _ ((B a v).valid c)
  apply le_of_not_gt
  intro lt
  apply absent
  rw [←dir a v,Box.mem_directions]
  exact lt

def levels [∀i,Fintype (V i)] (B : Family D V) (c : D) (a : P) : Finset ℝ :=
  univ.image fun v : V a=>(B a v).lo c

variable [∀i,Fintype (V i)]

theorem slice_card_le (B : Family D V) (c : D) (s : ℝ) (i : P) :
    Fintype.card (SliceLabels B c s i)≤Fintype.card (V i) := Fintype.card_subtype_le _

theorem sum_fixed_card (B : Family D V) (c : D) (S : Finset ℝ) (a : P)
    (flat : ∀v,(B a v).hi c=(B a v).lo c) :
    (∑s : S,Fintype.card (SliceLabels B c s.val a))≤Fintype.card (V a) := by
  rw [←Fintype.card_sigma]
  let f (u : (s : S) × SliceLabels B c s.val a) := u.2.val
  apply Fintype.card_le_of_injective f
  rintro ⟨s,v⟩ ⟨t,w⟩ eq
  change v.val=w.val at eq
  have hv : s.val=(B a v.val).lo c := le_antisymm (v.prop.2.trans_eq (flat v.val)) v.prop.1
  have hw : t.val=(B a w.val).lo c := le_antisymm (w.prop.2.trans_eq (flat w.val)) w.prop.1
  have same := Subtype.ext (hv.trans ((congrArg (fun z=>(B a z).lo c) eq).trans hw.symm))
  subst t
  exact congrArg (Sigma.mk s) (Subtype.ext eq)

end
end BoxDichotomy
