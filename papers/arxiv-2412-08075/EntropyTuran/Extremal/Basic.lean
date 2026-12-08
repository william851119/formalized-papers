import EntropyTuran.SpectralSpecial
import Mathlib.Order.LiminfLimsup

namespace EntropyTuran.Extremal
open Finset Function Filter CliquePowers
open scoped Classical Topology
noncomputable section

variable {U V W U' V' : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq W]
  [DecidableEq U'] [DecidableEq V']

/-- Hypergraph homomorphism, with every image an edge. For uniform graphs of the
same rank this forces the restriction to each edge to be injective. -/
def Hom (A : Finset (Finset U)) (B : Finset (Finset V)) : Prop :=
  ∃ f : U → V, ∀ E ∈ A, E.image f ∈ B

/-- A subhypergraph copy, allowing additional edges in the host. -/
def Embeds (A : Finset (Finset U)) (B : Finset (Finset V)) : Prop :=
  ∃ f : U ↪ V, ∀ E ∈ A, E.image f ∈ B

omit [DecidableEq U] in
theorem Embeds.hom {A : Finset (Finset U)} {B : Finset (Finset V)}
    (h : Embeds A B) : Hom A B := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,hf⟩

omit [DecidableEq U] in
theorem Hom.comp {A : Finset (Finset U)} {B : Finset (Finset V)} {C : Finset (Finset W)}
    (g : Hom B C) (f : Hom A B) : Hom A C := by
  obtain ⟨v,hv⟩ := g
  obtain ⟨u,hu⟩ := f
  exact ⟨v ∘ u,fun E hE => by simpa only [image_image] using hv _ (hu E hE)⟩

def relabel (A : Finset (Finset U)) (e : U ≃ V) : Finset (Finset V) :=
  A.image (fun E => E.image e)

omit [DecidableEq U] in
theorem relabel_mem {A : Finset (Finset U)} (e : U ≃ V) {E : Finset U} (h : E ∈ A) :
    E.image e ∈ relabel A e := mem_image_of_mem _ h

private theorem relabel_symm (A : Finset (Finset U)) (e : U ≃ V) :
    relabel (relabel A e) e.symm = A := by
  classical
  ext F
  simp [relabel, image_image, Function.comp_def]

omit [DecidableEq U] in
theorem embeds_relabel_forward (A : Finset (Finset U)) (e : U ≃ V) : Embeds A (relabel A e) :=
  ⟨e.toEmbedding,fun _ => relabel_mem e⟩

theorem embeds_relabel_back (A : Finset (Finset U)) (e : U ≃ V) : Embeds (relabel A e) A := by
  simpa only [relabel_symm] using embeds_relabel_forward (relabel A e) e.symm

theorem hom_relabel {A : Finset (Finset U)} {B : Finset (Finset V)} (u : U ≃ U') (v : V ≃ V') :
    Hom (relabel A u) (relabel B v) ↔ Hom A B :=
  ⟨fun h => (embeds_relabel_back B v).hom.comp (h.comp (embeds_relabel_forward A u).hom),
    fun h => (embeds_relabel_forward B v).hom.comp (h.comp (embeds_relabel_back A u).hom)⟩

omit [DecidableEq U] in
theorem Embeds.comp {A : Finset (Finset U)} {B : Finset (Finset V)} {C : Finset (Finset W)}
    (g : Embeds B C) (f : Embeds A B) : Embeds A C := by
  obtain ⟨v,hv⟩ := g
  obtain ⟨u,hu⟩ := f
  exact ⟨u.trans v,fun E hE => by simpa only [image_image,Function.Embedding.coe_trans] using hv _ (hu E hE)⟩

theorem embeds_relabel {A : Finset (Finset U)} {B : Finset (Finset V)} (u : U ≃ U') (v : V ≃ V') :
    Embeds (relabel A u) (relabel B v) ↔ Embeds A B :=
  ⟨fun h => (embeds_relabel_back B v).comp (h.comp (embeds_relabel_forward A u)),
    fun h => (embeds_relabel_forward B v).comp (h.comp (embeds_relabel_back A u))⟩

/-- An arbitrary collection of finite patterns. The collection can be infinite. -/
abbrev Family := (t : ℕ) → Finset (Finset (Fin t)) → Prop

def Free (F : Family) (A : Finset (Finset V)) : Prop := ∀ t B, F t B → ¬Embeds B A
def HomFree (F : Family) (A : Finset (Finset V)) : Prop := ∀ t B, F t B → ¬Hom B A

theorem HomFree.free {F : Family} {A : Finset (Finset V)} (h : HomFree F A) : Free F A :=
  fun t B ht emb => h t B ht emb.hom

theorem HomFree.of_hom {F : Family} {A : Finset (Finset U)} {B : Finset (Finset V)}
    (h : HomFree F B) (map : Hom A B) : HomFree F A := fun t C ht f => h t C ht (map.comp f)

def allGraphs (k n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((univ : Finset (Fin n)).powersetCard k).powerset

@[simp] theorem mem_allGraphs {k n : ℕ} {A : Finset (Finset (Fin n))} :
    A ∈ allGraphs k n ↔ Uniform A k := by
  simp [allGraphs,Subset,Uniform]

def extremalNumber (F : Family) (k n : ℕ) : ℕ :=
  ((allGraphs k n).filter (Free F)).sup card

def extremalDensity (F : Family) (k n : ℕ) : ℝ := (extremalNumber F k n : ℝ) / n.choose k

def turanDensity (F : Family) (k : ℕ) : ℝ := liminf (extremalDensity F k) atTop

theorem card_le_extremal {F : Family} {k n : ℕ} {A : Finset (Finset (Fin n))}
    (h : Uniform A k) (free : Free F A) : A.card ≤ extremalNumber F k n :=
  le_sup (f:=card) (mem_filter.mpr ⟨mem_allGraphs.mpr h,free⟩)

theorem extremalNumber_le (F : Family) (k n : ℕ) : extremalNumber F k n ≤ n.choose k := by
  apply Finset.sup_le
  intro A hA
  have h := (mem_filter.mp hA).1
  have bound := card_le_card (mem_powerset.mp h)
  simpa only [card_powersetCard,card_univ,Fintype.card_fin] using bound

end
end EntropyTuran.Extremal
