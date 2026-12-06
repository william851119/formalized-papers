import Kakeya.Along
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The selected family contains one line in each normalized direction.
Its points with incident directions are counted by direction and line parameter. -/

namespace Kakeya
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

def selectedDirections (base : (Fin n → F) → Fin (n+1) → F) (p : Fin (n+1) → F) :
    Finset (Fin n → F) := by
  classical
  exact Finset.univ.filter fun b ↦ ∃ t, linePoint (base b) (Fin.cons 1 b) t = p

theorem mem_selectedDirections (base : (Fin n → F) → Fin (n+1) → F) (p : Fin (n+1) → F) (b : Fin n → F) :
    b ∈ selectedDirections base p ↔ ∃ t, linePoint (base b) (Fin.cons 1 b) t = p := by
  classical
  simp [selectedDirections]

theorem sum_selectedDirections (K : Set (Fin (n+1) → F))
    (base : (Fin n → F) → Fin (n+1) → F)
    (contained : ∀ b t, linePoint (base b) (Fin.cons 1 b) t ∈ K) :
    ∑ p : K, (selectedDirections base p.val).card = Fintype.card F^(n+1) := by
  classical
  let f (u : (Fin n → F) × F) : (p : K) × ↥(selectedDirections base p.val) :=
    ⟨⟨_,contained u.1 u.2⟩,u.1,(mem_selectedDirections ..).mpr ⟨u.2,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨b,t⟩ ⟨c,u⟩ h
      have eq : b=c := congrArg (fun z : (p : K) × ↥(selectedDirections base p.val) ↦ z.2.val) h
      subst c
      have at0 := congrArg (fun z : (p : K) × ↥(selectedDirections base p.val) ↦ z.1.val 0) h
      have tu : t=u := by simpa [f,linePoint] using at0
      simp [tu]
    · rintro ⟨⟨p,hp⟩,⟨b,hb⟩⟩
      obtain ⟨t,rfl⟩ := (mem_selectedDirections ..).mp hb
      exact ⟨(b,t),rfl⟩
  have count := Fintype.card_congr (Equiv.ofBijective f bij)
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_sigma,Fintype.card_coe,pow_succ] using count.symm

def testSpace (F : Type*) [Field F] (n q r : ℕ) : Submodule F (Poly (Fin (n+1)) F) :=
  Finsupp.supported F F (testSupport n q r)

omit [Fintype F] in
theorem testSpace_finrank (n q r : ℕ) :
    Module.finrank F (testSpace F n q r) = (testIndices n q r).card := by
  classical
  let e : testSupport n q r ≃ ↥(testIndices n q r) :=
    splitExponent.subtypeEquiv fun _ ↦ Iff.rfl
  letI : Fintype (testSupport n q r) := Fintype.ofEquiv _ e.symm
  change Module.finrank F (Finsupp.supported F F (testSupport n q r)) = _
  rw [(Finsupp.supportedEquivFinsupp (M:=F) (R:=F) (testSupport n q r)).finrank_eq,Module.finrank_finsupp_self]
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

end
end Kakeya
