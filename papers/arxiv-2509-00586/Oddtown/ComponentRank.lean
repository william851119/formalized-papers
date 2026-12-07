import Oddtown.InnerRank
import Mathlib.Data.ZMod.QuotientRing

namespace Oddtown
open Matrix Finset
noncomputable section
variable {ι κ : Type*}

theorem FactorsThrough.map {R S : Type*} [CommRing R] [CommRing S]
    {A : Matrix ι κ R} {r : ℕ} (h : FactorsThrough A r) (f : R→+*S) :
    FactorsThrough (A.map f) r := by
  obtain ⟨X,Y,rfl⟩ := h
  exact ⟨X.map f,Y.map f,Matrix.map_mul⟩

/-- CRT component at the full power of p in ℓ. -/
def component {ℓ : ℕ} (pos : ℓ≠0) (p : ℓ.primeFactors) :
    ZMod ℓ →+* ZMod (p.val^ℓ.factorization p) :=
  (Pi.evalRingHom _ p).comp (ZMod.equivPi ℓ pos).toRingHom

theorem factorsThrough_components {ℓ r : ℕ} (pos : ℓ≠0) (A : Matrix ι κ (ZMod ℓ)) :
    FactorsThrough A r ↔ ∀ p : ℓ.primeFactors, FactorsThrough (A.map (component pos p)) r := by
  constructor
  · exact fun h p => h.map _
  · intro h
    choose X Y fac using h
    let e := ZMod.equivPi ℓ pos
    let U : Matrix ι (Fin r) (ZMod ℓ) := fun i a => e.symm (fun p => X p i a)
    let V : Matrix (Fin r) κ (ZMod ℓ) := fun a j => e.symm (fun p => Y p a j)
    refine ⟨U,V,?_⟩
    ext i j
    apply e.injective
    funext p
    change component pos p (A i j)=component pos p ((U*V) i j)
    have uv (a) : component pos p (U i a)=X p i a :=
      congrFun (e.apply_symm_apply (fun p => X p i a)) p
    have vv (a) : component pos p (V a j)=Y p a j :=
      congrFun (e.apply_symm_apply (fun p => Y p a j)) p
    simpa only [Matrix.mul_apply,map_sum,map_mul,uv,vv,Matrix.map_apply] using
      congrArg (fun M : Matrix ι κ _ => M i j) (fac p)

/-- Lemma 2.7. Minimum factorization width over the composite modulus
is the maximum of the minimum widths over its prime-power components. -/
theorem lemma2_7 [Fintype κ] {ℓ : ℕ} (pos : ℓ≠0) (A : Matrix ι κ (ZMod ℓ)) :
    innerRank A=univ.sup (fun p : ℓ.primeFactors => innerRank (A.map (component pos p))) := by
  apply Nat.le_antisymm
  · apply factorsThrough_iff.mp
    apply (factorsThrough_components pos A).mpr
    intro p; exact factorsThrough_iff.mpr (Finset.le_sup
      (f:=fun p => innerRank (A.map (component pos p))) (mem_univ p))
  · apply Finset.sup_le
    intro p _; exact factorsThrough_iff.mp ((factorsThrough_innerRank A).map _)

end
end Oddtown
