import Kakeya.Lines
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Spread
open Kakeya
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] {s : ℕ} {ι : Type*} [Fintype ι]

def markedPoints (a b : ι → Fin s → F) (T : ι → Finset F) : Finset (Fin (s+1) → F) :=
  Finset.univ.biUnion fun i ↦ (T i).image (linePoint (Fin.cons 0 (a i)) (Fin.cons 1 (b i)))

def slopesAt (a b : ι → Fin s → F) (T : ι → Finset F) (p : Fin (s+1) → F) : Finset (Fin s → F) :=
  (Finset.univ.filter fun i ↦ ∃ t ∈ T i, linePoint (Fin.cons 0 (a i)) (Fin.cons 1 (b i)) t = p).image b

theorem mem_markedPoints (a b : ι → Fin s → F) (T : ι → Finset F) (p : Fin (s+1) → F) :
    p ∈ markedPoints a b T ↔ ∃ i t, t ∈ T i ∧ linePoint (Fin.cons 0 (a i)) (Fin.cons 1 (b i)) t = p := by
  simp [markedPoints]

theorem mem_slopesAt (a b : ι → Fin s → F) (T : ι → Finset F) (p : Fin (s+1) → F) (v : Fin s → F) :
    v ∈ slopesAt a b T p ↔ ∃ i t, t ∈ T i ∧ linePoint (Fin.cons 0 (a i)) (Fin.cons 1 (b i)) t = p ∧ b i=v := by
  simp only [slopesAt, Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  aesop

theorem slope_count_pos (a b : ι → Fin s → F) (T : ι → Finset F) (p : ↥(markedPoints a b T)) :
    0 < (slopesAt a b T p).card := by
  obtain ⟨i,t,ht,e⟩ := (mem_markedPoints ..).mp p.property
  exact Finset.card_pos.mpr ⟨b i,(mem_slopesAt ..).mpr ⟨i,t,ht,e,rfl⟩⟩

/-- Counting marked incidences first on the lines and then at their points. -/
theorem incidence_mass (a b : ι → Fin s → F) (T : ι → Finset F) (ainj : Function.Injective a)
    (γ : ℕ) (size : ∀ i, (T i).card=γ) :
    ∑ p : ↥(markedPoints a b T), (slopesAt a b T p).card = γ * Fintype.card ι := by
  classical
  let f : ((i : ι) × ↥(T i)) → (p : ↥(markedPoints a b T)) × ↥(slopesAt a b T p) :=
    fun ⟨i,t⟩ ↦ ⟨⟨_,(mem_markedPoints ..).mpr ⟨i,t,t.property,rfl⟩⟩,
      ⟨b i,(mem_slopesAt ..).mpr ⟨i,t,t.property,rfl,rfl⟩⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i,t⟩ ⟨j,u⟩ h
      have beq : b i=b j := congrArg (fun z : (p : ↥(markedPoints a b T)) × ↥(slopesAt a b T p) ↦ z.2.val) h
      have eq : linePoint (Fin.cons 0 (a i)) (Fin.cons 1 (b i)) t.val =
          linePoint (Fin.cons 0 (a j)) (Fin.cons 1 (b j)) u.val :=
        congrArg (fun z : (p : ↥(markedPoints a b T)) × ↥(slopesAt a b T p) ↦ z.1.val) h
      have tu : t.val=u.val := by simpa [linePoint] using congrFun eq 0
      have ij := ainj (show a i=a j by
        funext k
        simpa [linePoint,beq,tu] using congrFun eq k.succ)
      subst j
      obtain rfl : t=u := Subtype.ext tu
      rfl
    · rintro ⟨⟨p,hp⟩,⟨v,hv⟩⟩
      obtain ⟨i,t,ht,rfl,rfl⟩ := (mem_slopesAt ..).mp hv
      exact ⟨⟨i,⟨t,ht⟩⟩,rfl⟩
  have count := Fintype.card_congr (Equiv.ofBijective f bij)
  simpa [Fintype.card_sigma,size,Nat.mul_comm] using count.symm

end
end Spread
