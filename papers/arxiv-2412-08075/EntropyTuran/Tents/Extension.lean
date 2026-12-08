import EntropyTuran.Tents.Sampling
import Mathlib.Data.Finset.Sum

namespace EntropyTuran.Tents
open CliquePowers Finset Function
open scoped Classical
noncomputable section
variable {U V : Type*} [DecidableEq U] [DecidableEq V] {k : ℕ}

/-- A partial graph is represented by its generating maximal faces. -/
def generated (M : Finset (Finset U)) (E : Finset U) : Prop := ∃ F ∈ M, E ⊆ F

abbrev ExtensionVertex (M : Finset (Finset U)) (k : ℕ) :=
  U ⊕ ((F : M) × Fin (k-F.val.card))

def extensionEdge {M : Finset (Finset U)} (k : ℕ) (F : M) : Finset (ExtensionVertex M k) :=
  F.val.disjSum (univ.map ⟨Sigma.mk F, sigma_mk_injective⟩)

def extension (M : Finset (Finset U)) (k : ℕ) : Finset (Finset (ExtensionVertex M k)) :=
  univ.image (extensionEdge k)

theorem extension_uniform (M : Finset (Finset U)) (sizes : ∀ F ∈ M, F.card ≤ k) :
    Uniform (extension M k) k := by
  intro E h
  obtain ⟨F,_,rfl⟩ := mem_image.mp h
  simp [extensionEdge, Nat.add_sub_of_le (sizes F F.prop)]

omit [DecidableEq U] in
/-- For uniform source and target edges, mapping each edge onto a host edge
is equivalent to preservation and injectivity on the generated partial graph. -/
theorem uniform_hom_iff {M : Finset (Finset U)}
    {G : Finset (Finset V)} (src : Uniform M k) (dst : Uniform G k) (f : U → V) :
    (∀ E ∈ M, E.image f ∈ G) ↔ PartialHom (generated M) G f := by
  constructor
  · intro maps E he
    obtain ⟨F,mem,sub⟩ := he
    have inj := card_image_iff.mp (show (F.image f).card = F.card by rw [src F mem,dst _ (maps _ mem)])
    exact ⟨inj.mono sub,_, maps _ mem,image_mono f sub⟩
  · intro ph E mem
    obtain ⟨inj,e,edge,sub⟩ := ph E ⟨E,mem,Subset.rfl⟩
    have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj, src E mem, dst _ edge])
    exact eq.symm ▸ edge

/-- Source Proposition 6.2. Restricting or extending a homomorphism on the
original vertices preserves precisely the partial-edge constraints. -/
theorem proposition6_2 {M : Finset (Finset U)}
    {G : Finset (Finset V)} (sizes : ∀ F ∈ M, F.card ≤ k) (dst : Uniform G k) (g : U → V) :
    PartialHom (generated M) G g ↔ ∃ f : ExtensionVertex M k → V,
      (∀ v, f (.inl v) = g v) ∧ ∀ E ∈ extension M k, E.image f ∈ G := by
  constructor
  · intro ph
    have chooseEdge (F : M) := ph F ⟨F,F.prop,Subset.rfl⟩
    choose eg heg sub using fun F => (chooseEdge F).2
    have size (F : M) : ((eg F) \ F.val.image g).card = k - F.val.card := by
      rw [card_sdiff_of_subset (sub F),dst _ (heg F),card_image_of_injOn (chooseEdge F).1]
    let ext (F : M) := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (size F))).symm
    let f : ExtensionVertex M k → V := Sum.elim g (fun ⟨F,j⟩ => (ext F j).val)
    refine ⟨f,fun _ => rfl,?_⟩
    intro E h
    obtain ⟨F,_,rfl⟩ := mem_image.mp h
    suffices eq : (extensionEdge k F).image f = eg F from eq.symm ▸ heg F
    apply Finset.ext
    intro v
    constructor
    · intro hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      cases a with
      | inl u => exact sub F (mem_image_of_mem g (inl_mem_disjSum.mp ha))
      | inr j =>
        obtain ⟨t,_,rfl⟩ := mem_map.mp (inr_mem_disjSum.mp ha)
        exact (mem_sdiff.mp (ext F t).prop).1
    · intro hv
      by_cases h : v ∈ F.val.image g
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
        exact mem_image.mpr ⟨.inl u,inl_mem_disjSum.mpr hu,rfl⟩
      · let t : ↥(eg F \ F.val.image g) := ⟨v, mem_sdiff.mpr ⟨hv,h⟩⟩
        refine mem_image.mpr ⟨.inr ⟨F,(ext F).symm t⟩,?_,?_⟩
        · exact inr_mem_disjSum.mpr (mem_map.mpr ⟨_,mem_univ _,rfl⟩)
        · exact congrArg Subtype.val ((ext F).apply_symm_apply t)
  · rintro ⟨f,agrees,hom⟩ E ⟨F,hF,sub⟩
    let B := extensionEdge k (⟨F,hF⟩ : M)
    have b : B ∈ extension M k := mem_image_of_mem _ (mem_univ _)
    have inj : Set.InjOn f B := card_image_iff.mp (by rw [dst _ (hom B b),extension_uniform M sizes B b])
    have inc (v) (h : v ∈ E) : Sum.inl v ∈ B := inl_mem_disjSum.mpr (sub h)
    constructor
    · intro x hx y hy eq
      exact Sum.inl.inj (inj (inc x hx) (inc y hy) ((agrees x).trans (eq.trans (agrees y).symm)))
    · refine ⟨_,hom B b,?_⟩
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨.inl u,inc u hu,agrees u⟩

end
end EntropyTuran.Tents
