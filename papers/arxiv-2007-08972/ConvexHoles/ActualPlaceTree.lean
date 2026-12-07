import ConvexHoles.TowerRamificationScale
import ConvexHoles.TowerMass

namespace ConvexHoles.Tower
open IsLocalRing Ideal
open scoped Classical
noncomputable section

abbrev DiscretePlaces (K : Type*) [Field K] := {R : ValuationSubring K // IsDiscreteValuationRing R}

instance placeDvr {K : Type*} [Field K] (p : DiscretePlaces K) :
    IsDiscreteValuationRing p.1 := p.2

section Transition
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

def parentPlace (q : DiscretePlaces L) : DiscretePlaces K :=
  ⟨q.1.comap (algebraMap K L),comap_dvr q.1⟩

def placeAsChild (q : DiscretePlaces L) : PlacesOver (L:=L) (parentPlace (K:=K) q).1 := ⟨q.1,rfl⟩

variable (L)
local instance modelDedekind (p : DiscretePlaces K) : IsDedekindDomain (integralClosure p.1 L) :=
  integralClosure.isDedekindDomain p.1 K L

local instance modelFrac (p : DiscretePlaces K) : IsFractionRing (integralClosure p.1 L) L :=
  IsIntegralClosure.isFractionRing_of_finite_extension p.1 K L _

local instance modelFinite (p : DiscretePlaces K) : Module.Finite p.1 (integralClosure p.1 L) :=
  IsIntegralClosure.finite p.1 K L _

local instance childrenFintype (p : DiscretePlaces K) : Fintype (PlacesOver (L:=L) p.1) :=
  allPlaceFintype L p.1

def childEmbedding (p : DiscretePlaces K) : PlacesOver (L:=L) p.1 ↪ DiscretePlaces L :=
  ⟨fun W => ⟨W.1,extension_dvr p.1 W⟩,
    fun _ _ e => Subtype.ext (congrArg (fun q : DiscretePlaces L => q.1) e)⟩

def placeFiber (p : DiscretePlaces K) : Finset (DiscretePlaces L) :=
  Finset.univ.map (childEmbedding L p)

theorem mem_placeFiber (p : DiscretePlaces K) (q : DiscretePlaces L) :
    q ∈ placeFiber L p ↔ parentPlace q=p := by
  constructor
  · intro h
    obtain ⟨W,_,e⟩ := Finset.mem_map.mp h
    exact e ▸ Subtype.ext W.2
  · intro e
    exact Finset.mem_map.mpr ⟨⟨q.1,congrArg Subtype.val e⟩,Finset.mem_univ _,Subtype.ext rfl⟩

variable {L}
def placeRamification (q : DiscretePlaces L) : ℕ := ramificationAt _ (placeAsChild (K:=K) q)
def placeInertia (q : DiscretePlaces L) : ℕ := inertiaAt _ (placeAsChild (K:=K) q)

private theorem ram_at (p : DiscretePlaces K) (q : DiscretePlaces L) (h : parentPlace q = p) :
    placeRamification (K:=K) q = ramificationAt p.1 ⟨q.1,congrArg Subtype.val h⟩ := by subst p; rfl

private theorem inertia_at (p : DiscretePlaces K) (q : DiscretePlaces L) (h : parentPlace q = p) :
    placeInertia (K:=K) q = inertiaAt p.1 ⟨q.1,congrArg Subtype.val h⟩ := by subst p; rfl

theorem fundamental_over_places (p : DiscretePlaces K) :
    ∑ q ∈ placeFiber L p, placeRamification (K:=K) q * placeInertia (K:=K) q = Module.finrank K L := by
  rw [placeFiber,Finset.sum_map]
  calc
    _ = ∑ W : PlacesOver (L:=L) p.1, ramificationAt p.1 W * inertiaAt p.1 W := by
      apply Finset.sum_congr rfl
      intro W _
      have h : parentPlace (childEmbedding L p W) = p := Subtype.ext W.2
      exact congrArg₂ (·*·) (ram_at _ _ h) (inertia_at _ _ h)
    _ = _ := (sum_over_valuations L p.1).trans (Ideal.sum_ramification_inertia _ K L
      (IsDiscreteValuationRing.not_a_field p.1))

theorem place_degree_above [CharP K 2] (p : DiscretePlaces K) (q : DiscretePlaces L)
    (h : q∈placeFiber L p) : Nat.log 2 (Nat.card (ResidueField q.1)) =
      Nat.log 2 (Nat.card (ResidueField p.1))*placeInertia (K:=K) q := by
  have e := (mem_placeFiber L p q).mp h
  subst p
  exact extension_degree _ (placeAsChild (K:=K) q)

theorem place_indices_pos (q : DiscretePlaces L) :
    0<placeRamification (K:=K) q ∧ 0<placeInertia (K:=K) q :=
  ramification_inertia_pos _ (placeAsChild (K:=K) q)

theorem place_restriction (q : DiscretePlaces L) (a : K) :
    normalizedValuation q.1 (algebraMap K L a) =
      (normalizedValuation (parentPlace (K:=K) q).1 a) ^ placeRamification (K:=K) q := by
  letI : IsDiscreteValuationRing (placeAsChild (K:=K) q).1 := q.2
  exact normalized_restriction _ (placeAsChild (K:=K) q) a

end Transition

instance towerStepAlgebra (k : ℕ) : Algebra (level k).carrier (level (k+1)).carrier :=
  AdjoinRoot.instAlgebra (stepPolynomial (level k).x)

instance towerStepIrreducible (k : ℕ) : Fact (Irreducible (stepPolynomial (level k).x)) :=
  ⟨stepPolynomial_irreducible (level k).infinity (level k).simple⟩

instance towerStepFinite (k : ℕ) : FiniteDimensional (level k).carrier (level (k+1)).carrier :=
  stepFinite (level k).x

instance towerStepSeparable (k : ℕ) : Algebra.IsSeparable (level k).carrier (level (k+1)).carrier :=
  step_field_separable (level k).x

/-- The entire tree of discrete valuation rings in the binary tower.
Index zero is the original rational function field. -/
def actualPlaceTree : QuadraticPlaceTree (fun k => DiscretePlaces (level k).carrier) where
  parent _ q := parentPlace q
  fiber k p := placeFiber (level (k+1)).carrier p
  mem_fiber k := mem_placeFiber (level (k+1)).carrier
  degree _ p := Nat.log 2 (Nat.card (ResidueField p.1))
  ramification k q := placeRamification (K:=(level k).carrier) q
  inertia k q := placeInertia (K:=(level k).carrier) q
  degree_above _ := place_degree_above
  fundamental k p := (fundamental_over_places (L:=(level (k+1)).carrier) p).trans (step_finrank (level k).x)

end
end ConvexHoles.Tower
