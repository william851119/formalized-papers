import ConvexHoles.TowerStep
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace ConvexHoles.Tower
open PowerSeries
noncomputable section
open scoped Classical

variable {K : Type} [Field K]

/-- An element has a power-series expansion at this branch with constant value c. -/
def HasValue (f : K →+* FractionRing Series) (a : K) (c : Constants) : Prop :=
  ∃ s : Series, f a=algebraMap Series (FractionRing Series) s ∧ constantCoeff s=c

theorem HasValue.zero (f : K →+* FractionRing Series) : HasValue f 0 0 :=
  ⟨0,by simp,by simp⟩

theorem HasValue.one (f : K →+* FractionRing Series) : HasValue f 1 1 :=
  ⟨1,by simp,by simp⟩

theorem HasValue.sub {f : K →+* FractionRing Series} {x y : K} {a b : Constants}
    (hx : HasValue f x a) (hy : HasValue f y b) : HasValue f (x-y) (a-b) := by
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  exact ⟨s-t,by simp [hs,ht],by simp⟩

theorem HasValue.mul {f : K →+* FractionRing Series} {x y : K} {a b : Constants}
    (hx : HasValue f x a) (hy : HasValue f y b) : HasValue f (x*y) (a*b) := by
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  exact ⟨s*t,by simp [hs,ht],by simp⟩

/-- The place consists of the global field elements whose local expansion is regular. -/
def place (f : K →+* FractionRing Series) : ValuationSubring K :=
  ((ValuationRing.valuation Series (FractionRing Series)).comap f).valuationSubring

theorem mem_place_iff (f : K →+* FractionRing Series) (x : K) :
    x∈place f ↔ ∃ s : Series, f x=algebraMap Series (FractionRing Series) s := by
  change f x ∈ (ValuationRing.valuation Series (FractionRing Series)).integer ↔ _
  simpa only [eq_comm] using
    (ValuationRing.mem_integer_iff Series (FractionRing Series) (f x))

theorem HasValue.mem {f : K →+* FractionRing Series} {x : K} {a : Constants}
    (h : HasValue f x a) : x∈place f := by
  obtain ⟨s,hs,_⟩ := h
  exact (mem_place_iff f x).mpr ⟨s,hs⟩

def expansion (f : K →+* FractionRing Series) : place f →+* Series :=
  (ValuationRing.equivInteger Series (FractionRing Series)).symm.toRingHom.comp
    { toFun := fun x => ⟨f x,x.property⟩
      map_zero' := Subtype.ext (map_zero f)
      map_one' := Subtype.ext (map_one f)
      map_add' := fun x y => Subtype.ext (map_add f (x:K) (y:K))
      map_mul' := fun x y => Subtype.ext (map_mul f (x:K) (y:K)) }

theorem expansion_spec (f : K →+* FractionRing Series) (x : place f) :
    algebraMap Series (FractionRing Series) (expansion f x)=f x := by
  let e := ValuationRing.equivInteger Series (FractionRing Series)
  exact congrArg Subtype.val (e.apply_symm_apply (⟨f x,x.property⟩ : (ValuationRing.valuation Series (FractionRing Series)).integer))

def atZero (f : K →+* FractionRing Series) : place f →+* Constants :=
  constantCoeff.comp (expansion f)

theorem HasValue.atZero_eq {f : K →+* FractionRing Series} {x : K} {a : Constants}
    (h : HasValue f x a) : atZero f ⟨x,h.mem⟩=a := by
  let t : place f := ⟨x,h.mem⟩
  change constantCoeff (expansion f t)=a
  obtain ⟨s,hs,coeff⟩ := h
  have eq := (IsFractionRing.injective Series (FractionRing Series)) ((expansion_spec f t).trans hs)
  rw [eq,coeff]

theorem atZero_isUnit {f : K →+* FractionRing Series} {x : place f} (h : atZero f x≠0) :
    IsUnit x := by
  let s := expansion f x
  let u := Units.mk0 (atZero f x) h
  have hprod := congrArg (algebraMap Series (FractionRing Series)) (mul_invOfUnit s u rfl)
  rw [map_mul,map_one,expansion_spec] at hprod
  have nz : (x:K)≠0 := by intro e; have eq : x=0 := Subtype.ext e; simp [eq] at h
  have fx := f.injective.ne nz
  simp only [map_zero] at fx
  have invmem : (x:K)⁻¹∈place f := by
    apply (mem_place_iff f _).mpr
    refine ⟨invOfUnit s u,?_⟩
    rw [map_inv₀]
    exact inv_eq_of_mul_eq_one_right hprod
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,invmem⟩,Subtype.ext (mul_inv_cancel₀ nz)⟩

/-- The residue of a global function at a split branch belongs to F₄. -/
def residueEmbedding (f : K →+* FractionRing Series) : IsLocalRing.ResidueField (place f) →+* Constants :=
  Ideal.Quotient.lift _ (atZero f) (by
    intro x hx
    change atZero f x=0
    by_contra h
    exact hx (atZero_isUnit h))

theorem HasValue.mem_nonunits_iff {f : K →+* FractionRing Series} {x : K} {c : Constants}
    (h : HasValue f x c) : x∈(place f).nonunits ↔ c=0 := by
  change ((⟨x,h.mem⟩ : place f):K)∈(place f).nonunits ↔ c=0
  rw [ValuationSubring.coe_mem_nonunits_iff,IsLocalRing.mem_maximalIdeal]
  constructor
  · intro nonunit
    by_contra nonzero
    exact nonunit (atZero_isUnit (h.atZero_eq.trans_ne nonzero))
  · intro zero unit
    have H := unit.map (atZero f)
    rw [h.atZero_eq,zero] at H
    exact not_isUnit_zero H

end
end ConvexHoles.Tower
