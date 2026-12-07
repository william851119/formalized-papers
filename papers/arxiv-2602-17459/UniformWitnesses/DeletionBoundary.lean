import UniformWitnesses.Injection
import UniformWitnesses.Sunflower

namespace UniformWitnesses.DeletionBoundary

open Finset
set_option maxRecDepth 8000

private abbrev V := Fin 10

private def F : Finset (Finset V) :=
  univ.image (fun i : Fin 8 => ({0,1,⟨i+2,by omega⟩} : Finset V))

private def W (X : Finset V) : Finset V :=
  if (X∩{2,3,4,5}).Nonempty then {0} else {1}

private def cores (B : Finset V) : Finset (Finset V) :=
  if B={0} then {{1}} else if B={1} then {{0}} else ∅

private def center (B : Finset V) : V := if B={0} then 1 else 0

private theorem both {X : Finset V} (h : X∈F) : 0∈X ∧ 1∈X := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  simp

private def concreteModel (B : Finset V) : Model F W B 2 1 where
  cores := cores B
  small := by
    by_cases h : B={0} <;> by_cases k : B={1} <;> simp [cores,h,k]
  away := by
    by_cases h : B={0}
    · subst B; simp [cores]
    by_cases k : B={1}
    · subst B; simp [cores]
    simp [cores,h,k]
  intersects := by
    by_cases h : B={0} <;> by_cases k : B={1} <;> simp [cores,h,k]
  covers := by
    by_cases h : B={0}
    · subst B; intro X hx _; simpa [cores] using (both hx).2
    by_cases k : B={1}
    · subst B; intro X hx _; simpa [cores] using (both hx).1
    intro X _ e
    unfold W at e
    split at e
    · exact False.elim (h e.symm)
    · exact False.elim (k e.symm)
  hits := by
    by_cases h : B={0}
    · subst B; intro X hx _ A ha
      have : A={1} := by simpa [cores] using ha
      exact ⟨1,mem_inter.mpr ⟨by simp [this],(both hx).2⟩⟩
    by_cases k : B={1}
    · subst B; intro X hx _ A ha
      have : A={0} := by simpa [cores] using ha
      exact ⟨0,mem_inter.mpr ⟨by simp [this],(both hx).1⟩⟩
    simp [cores,h,k]
  bounded := by
    have bound : 1≤modelBound 2 := by decide
    by_cases h : B={0} <;> by_cases k : B={1} <;> simp [cores,h,k,bound]

private def M : System V 2 1 where
  F := F
  W := W
  uniform := by
    intro X hX
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    have h₁ : (1:V)≠⟨i+2,by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have h₀ : (0:V)≠⟨i+2,by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [h₀,h₁]
  witness := by
    intro X hx
    have common (Y) (hy : Y∈F) : 0∈X∩Y ∧ 1∈X∩Y :=
      ⟨mem_inter.mpr ⟨(both hx).1,(both hy).1⟩,mem_inter.mpr ⟨(both hx).2,(both hy).2⟩⟩
    unfold W
    split
    · refine ⟨⟨singleton_subset_iff.mpr (both hx).1,fun Y hy eq => ?_⟩,card_singleton _⟩
      have : (1:V)∈({0}:Finset V) := eq ▸ (common Y hy).2
      exact (by decide : (1:V)∉({0}:Finset V)) this
    · refine ⟨⟨singleton_subset_iff.mpr (both hx).2,fun Y hy eq => ?_⟩,card_singleton _⟩
      have : (0:V)∈({1}:Finset V) := eq ▸ (common Y hy).1
      exact (by decide : (0:V)∉({1}:Finset V)) this
  model := concreteModel
  center := center
  center_spec := by
    intro B h
    by_cases h₀ : B={0}
    · subst B; decide
    by_cases h₁ : B={1}
    · subst B; decide
    simp [concreteModel,cores,h₀,h₁] at h

private theorem models_reached {B : Finset V} (b : B∈M.witnesses) :
    let P := (F.filter (W · = B)).image (·\B)
    P.card=4 ∧ Petals {M.center B} P := by
  have e : M.witnesses={{0},{1}} := by decide
  rw [e,mem_insert,mem_singleton] at b
  rcases b with rfl|rfl <;> unfold Petals SmallVC.Petals <;> decide

private theorem B1_eq : M.B1={{0},{1}} := by
  classical
  ext B
  rw [M.mem_B1,show M.witnesses={{0},{1}} by decide]
  constructor
  · exact And.left
  · intro hb
    refine ⟨hb,?_⟩
    rcases mem_insert.mp hb with rfl|h
    · exact ⟨1,by decide⟩
    · obtain rfl := mem_singleton.mp h
      exact ⟨0,by decide⟩

def initial (M : System V 2 1) (B : Finset V) :=
  (M.F.filter (M.W · = B)).image (·\B)

/-- In the construction prescribed after Lemma 2.4 all eight rows belong to both
singleton fibers. The two different single-vertex deletions give sixteen images. -/
theorem strict_image_count :
    ∃ M : System (Fin 10) 2 1, M.F1.card=8 ∧ M.E.card=16 ∧
      ∀ B∈M.witnesses, (initial M B).card=4 ∧ Petals {M.center B} (initial M B) := by
  refine ⟨M,?_,?_,fun _ => models_reached⟩
  · rw [System.F1,B1_eq]
    decide
  · rw [System.E,B1_eq]
    decide

end UniformWitnesses.DeletionBoundary
