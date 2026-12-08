import BrownErdosSos.Transversal
import BrownErdosSos.NibbleSampling

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N q : ℕ}

abbrev Atom (B : Graph V) (N : ℕ) := Transversal V N ⊕ Mark B N

def sampleRate (B : Graph V) (N : ℕ) (ρ δ : ℝ) : Atom B N→ℝ := Sum.elim (fun _=>ρ) (fun _=>δ)

def selected (B : Graph V) (ω : Finset (Atom B N)) : Finset (Transversal V N) :=
  univ.filter fun f=>Sum.inl f∈ω ∧ ∀p : B,Sum.inr ⟨p,restriction p.val f⟩∈ω

def requirements (B : Graph V) (F : Fin q→Transversal V N) : Finset (Atom B N) :=
  (univ.image F).disjSum (usedMarks B F)

theorem selected_all (B : Graph V) (F : Fin q→Transversal V N) (ω : Finset (Atom B N)) :
    (∀i,F i∈selected B ω) ↔ requirements B F⊆ω := by
  constructor
  · intro all z hz
    rcases mem_disjSum.mp hz with ⟨f,hf,rfl⟩|⟨⟨p,mark⟩,hm,rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hf
      exact (mem_filter.mp (all i)).2.1
    · obtain ⟨i,_,eq⟩ := mem_image.mp (mem_sigma.mp hm).2
      change restriction p.val (F i)=mark at eq
      subst mark
      exact (mem_filter.mp (all i)).2.2 p
  · intro sub i
    refine mem_filter.mpr ⟨mem_univ _,sub (inl_mem_disjSum.mpr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)),?_⟩
    intro p
    apply sub
    apply inr_mem_disjSum.mpr
    exact mem_sigma.mpr ⟨mem_univ _,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

/-- Probability that all members of one tuple are selected. Repeated
maps are excluded, while each shared dangerous-set image is sampled only once. -/
theorem tuple_probability (B : Graph V) (F : Fin q→Transversal V N) (inj : Function.Injective F)
    (ρ δ : ℝ) :
    Nibble.prob univ (sampleRate B N ρ δ) (fun ω=>∀i,F i∈selected B ω)=
      ρ^q*δ^(q*B.card-dangerousOverlap B F) := by
  have same : (fun ω=>∀i,F i∈selected B ω)=(fun ω=>requirements B F⊆ω) :=
    funext fun ω=>propext (selected_all B F ω)
  rw [same,Nibble.prob_all _ _ _ (subset_univ _),requirements,prod_disjSum]
  have cnt : (usedMarks B F).card=q*B.card-dangerousOverlap B F := by
    have eq := usedMarks_add_overlap B F
    omega
  simp [sampleRate,card_image_of_injective _ inj,cnt]

theorem single_probability (B : Graph V) (f : Transversal V N) (ρ δ : ℝ) :
    Nibble.prob univ (sampleRate B N ρ δ) (fun ω=>f∈selected B ω)=ρ*δ^B.card := by
  let F : Fin 1→Transversal V N := fun _=>f
  have eq (p : B) : (imagesAt F p.val).card=1 := by simp [imagesAt,F]
  have zero : dangerousOverlap B F=0 := by simp [dangerousOverlap,eq]
  simpa [F,zero] using tuple_probability B F (fun _ _ _=>Subsingleton.elim ..) ρ δ

end
end BrownErdosSos.Alteration
