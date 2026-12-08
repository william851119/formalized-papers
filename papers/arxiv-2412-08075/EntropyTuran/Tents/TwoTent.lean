import EntropyTuran.Tents.Extension

namespace EntropyTuran.Tents
open CliquePowers Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {k : ℕ} {G : Finset (Finset V)}

/-- Base vertices are `some i`, and the apex is `none`. -/
def baseFace (k : ℕ) : Finset (Option (Fin k)) := univ.map Embedding.some

def apexFace (D : Finset (Fin k)) : Finset (Option (Fin k)) := insertNone D

/-- Maximal partial faces of a two-part tent. Its two nonempty blocks
partition the base. -/
def twoTentFaces (D : Finset (Fin k)) : Finset (Finset (Option (Fin k))) :=
  {baseFace k,apexFace D,apexFace Dᶜ}

def TwoTentFree (G : Finset (Finset V)) (k : ℕ) : Prop :=
  ∀ D : Finset (Fin k), D.Nonempty → Dᶜ.Nonempty →
    ¬∃ f : ExtensionVertex (twoTentFaces D) k → V, ∀ E ∈ extension (twoTentFaces D) k, E.image f ∈ G

/-- A possible apex over the specified base positions. -/
def Fits (G : Finset (Finset V)) (D : Finset (Fin k)) (s : Ordered G k) (w : V) : Prop :=
  w ∉ D.image s.tuple ∧ ∃ e ∈ G, insert w (D.image s.tuple) ⊆ e

theorem fits_mono {D B : Finset (Fin k)} (sub : D ⊆ B) {s : Ordered G k} {w : V}
    (h : Fits G B s w) : Fits G D s w := by
  obtain ⟨fresh,e,he,target⟩ := h
  exact ⟨fun mem => fresh (image_mono _ sub mem),e,he,(insert_subset_insert _ (image_mono _ sub)).trans target⟩

private theorem face_sizes {D : Finset (Fin k)} (ne : D.Nonempty) (cn : Dᶜ.Nonempty) :
    ∀ E ∈ twoTentFaces D, E.card ≤ k := by
  have dpos := card_pos.mpr ne
  have cpos := card_pos.mpr cn
  have cap : D.card ≤ k := by simpa using card_le_univ D
  rw [card_compl,Fintype.card_fin] at cpos
  intro E h
  simp only [twoTentFaces,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · simp [baseFace]
  · rw [apexFace,card_insertNone]
    omega
  · rw [apexFace,card_insertNone,card_compl,Fintype.card_fin]
    omega

private theorem apex_ok {D : Finset (Fin k)} {s : Ordered G k} {w : V} (fit : Fits G D s w) :
    Set.InjOn (Option.elim · w s.tuple) (apexFace D) ∧
      ∃ e ∈ G,(apexFace D).image (Option.elim · w s.tuple) ⊆ e := by
  obtain ⟨fresh,e,mem,sub⟩ := fit
  have some_mem (a) : some a ∈ apexFace D ↔ a ∈ D := by simp [apexFace]
  have diff (a) (h : a ∈ D) : s.tuple a ≠ w := by
    intro eq; exact fresh (eq ▸ mem_image_of_mem _ h)
  constructor
  · intro a ha b hb eq
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact False.elim (diff b (some_mem b |>.mp hb) eq.symm)
    | some a =>
      cases b with
      | none => exact False.elim (diff a (some_mem a |>.mp ha) eq)
      | some b => exact congrArg some (s.tuple_injective eq)
  · refine ⟨e,mem,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    cases a with
    | none => exact sub (mem_insert_self _ _)
    | some a => exact sub (mem_insert_of_mem (mem_image_of_mem _ ((some_mem a).mp ha)))

theorem no_complementary_apex (free : TwoTentFree G k) (dst : Uniform G k)
    {D : Finset (Fin k)} (ne : D.Nonempty) (cn : Dᶜ.Nonempty) (s : Ordered G k) (w : V)
    (f : Fits G D s w) (g : Fits G Dᶜ s w) : False := by
  let obs (j : Option (Fin k)) := j.elim w s.tuple
  have base : Set.InjOn obs (baseFace k) ∧ ∃e ∈ G,(baseFace k).image obs ⊆ e := by
    constructor
    · intro a ha b hb eq
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := mem_map.mp hb
      exact congrArg some (s.tuple_injective eq)
    · refine ⟨s.1.val,s.1.prop,?_⟩
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hu
      exact (s.2 i).prop
  have part : PartialHom (generated (twoTentFaces D)) G obs := by
    rintro E ⟨B,hB,sub⟩
    have good : Set.InjOn obs B ∧ ∃e∈G,B.image obs ⊆ e := by
      simp only [twoTentFaces,mem_insert,mem_singleton] at hB
      rcases hB with rfl|rfl|rfl
      · exact base
      · exact apex_ok f
      · exact apex_ok g
    obtain ⟨inj,e,mem,incl⟩ := good
    exact ⟨inj.mono sub,e,mem,(image_mono _ sub).trans incl⟩
  obtain ⟨h,_,hh⟩ := (proposition6_2 (face_sizes ne cn) dst obs).mp part
  exact free D ne cn ⟨h,hh⟩

end
end EntropyTuran.Tents
