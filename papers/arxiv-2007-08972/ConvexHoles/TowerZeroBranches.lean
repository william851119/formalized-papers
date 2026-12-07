import ConvexHoles.BinaryTower
import ConvexHoles.ArtinSchreier
import Mathlib.RingTheory.LaurentSeries

namespace ConvexHoles.Tower
open PowerSeries WithZero
open scoped WithZero Classical CharTwo RatFunc
noncomputable section

abbrev BinaryLaurent := LaurentSeries BitField
private abbrev inc := algebraMap FormalBits BinaryLaurent

/-- Expansion at the continuing zero branch, with the first global
coordinate as local parameter at every stage. -/
structure ZeroExpansion {k : ℕ} (L : Level k) where
  hom : L.carrier →+* BinaryLaurent
  coordinate : FormalBits
  evaluate : hom L.x=inc coordinate
  zero : constantCoeff coordinate=0
  parameter : ∃ a : L.carrier, hom a=inc PowerSeries.X

def baseZero : ZeroExpansion base where
  hom := algebraMap (RatFunc BitField) BinaryLaurent
  coordinate := PowerSeries.X
  evaluate := RatFunc.coe_X.trans PowerSeries.coe_X.symm
  zero := constantCoeff_X
  parameter := ⟨RatFunc.X,RatFunc.coe_X.trans PowerSeries.coe_X.symm⟩

namespace ZeroExpansion
variable {k : ℕ} {L : Level k} (E : ZeroExpansion L)

def localRoot := artinSchreierRoot (E.coordinate^3)

theorem local_equation : E.localRoot^2+E.localRoot=E.coordinate^3 :=
  artinSchreierRoot_equation _ (by simp [E.zero])

@[simp] theorem local_constant : constantCoeff E.localRoot=0 := root_constant _

def childRoot (switch : Bool) := E.localRoot + if switch then 1 else 0

@[simp] theorem child_constant (switch : Bool) :
    constantCoeff (E.childRoot switch)=if switch then 1 else 0 := by cases switch <;> simp [childRoot]

theorem child_equation (switch : Bool) :
    (E.childRoot switch)^2+E.childRoot switch = E.coordinate^3 := by
  cases switch with
  | false => simpa [childRoot] using E.local_equation
  | true =>
    simp only [childRoot,if_true]
    have two : (2:FormalBits)=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (PowerSeries.C (R:=BitField)) (CharTwo.two_eq_zero (R:=BitField))
    linear_combination E.local_equation + (E.localRoot+1)*two

def childHom (switch : Bool) : L.next.carrier →+* BinaryLaurent :=
  AdjoinRoot.lift E.hom (inc (E.childRoot switch)) (by
    simp only [stepPolynomial,Polynomial.eval₂_sub,Polynomial.eval₂_add,Polynomial.eval₂_pow,
      Polynomial.eval₂_X,Polynomial.eval₂_C,map_pow,E.evaluate]
    rw [sub_eq_zero,←map_pow,←map_add,←map_pow,E.child_equation])

theorem child_base (switch : Bool) (a : L.carrier) :
    E.childHom switch (AdjoinRoot.of (stepPolynomial L.x) a)=E.hom a :=
  AdjoinRoot.lift_of ..

theorem child_root (switch : Bool) :
    E.childHom switch (AdjoinRoot.root (stepPolynomial L.x))=inc (E.childRoot switch) :=
  AdjoinRoot.lift_root ..

/-- The regular quotient z/x equals x² divided by the unit 1+z. -/
def nextSeries : FormalBits := E.coordinate^2*invOfUnit (E.localRoot+1) 1

theorem next_coordinate_mul : E.nextSeries * E.coordinate=E.localRoot := by
  have inv := mul_invOfUnit (E.localRoot+1) 1 (by simp)
  calc
    _ = E.coordinate^3*invOfUnit (E.localRoot+1) 1 := by unfold nextSeries; ring
    _ = E.localRoot*((E.localRoot+1)*invOfUnit (E.localRoot+1) 1) := by rw [←E.local_equation]; ring
    _ = _ := by rw [inv,mul_one]

set_option backward.isDefEq.respectTransparency false in
def next : ZeroExpansion L.next where
  hom := E.childHom false
  coordinate := E.nextSeries
  evaluate := by
    have nz : L.x≠0 := by
      intro eq
      have H := L.simple
      rw [eq,map_zero] at H
      exact WithZero.exp_ne_zero H.symm
    have xnz : inc E.coordinate≠0 := by rw [←E.evaluate]; exact E.hom.injective.ne nz |> (by simpa using ·)
    letI : Fact (Irreducible (stepPolynomial L.x)) := ⟨stepPolynomial_irreducible L.infinity L.simple⟩
    let f : AdjoinRoot (stepPolynomial L.x) →+* BinaryLaurent := E.childHom false
    change f (AdjoinRoot.root (stepPolynomial L.x) / AdjoinRoot.of _ L.x)=inc E.nextSeries
    rw [map_div₀ f]
    have imgRoot : f (AdjoinRoot.root (stepPolynomial L.x))=inc (E.childRoot false) := E.child_root false
    have imgX : f (AdjoinRoot.of _ L.x)=E.hom L.x := E.child_base false L.x
    rw [imgRoot,imgX,E.evaluate,div_eq_iff xnz,←map_mul,E.next_coordinate_mul]
    simp [childRoot]
  zero := by simp [nextSeries,E.zero]
  parameter := by
    obtain ⟨a,ha⟩ := E.parameter
    exact ⟨AdjoinRoot.of (stepPolynomial L.x) a,(E.child_base false a).trans ha⟩

end ZeroExpansion

def zeroExpansion : (k : ℕ) → ZeroExpansion (level k)
  | 0 => baseZero
  | k+1 => (zeroExpansion k).next

def binaryVal {K : Type} [Field K] (f : K →+* BinaryLaurent) : Valuation K ℤᵐ⁰ :=
  (Valued.v : Valuation BinaryLaurent ℤᵐ⁰).comap f

private theorem val_small_of_constant_zero {f : FormalBits} (h : constantCoeff f=0) :
    Valued.v (inc f)<(1:ℤᵐ⁰) := by
  have bound := (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero BitField (d:=1) f).mpr (by
    intro i hi
    obtain rfl : i=0 := by omega
    simpa [coeff_zero_eq_constantCoeff] using h)
  exact bound.trans_lt (by rw [←WithZero.exp_zero (M:=ℤ)]; exact WithZero.exp_lt_exp.mpr (by decide))

theorem residues_of_binary_expansion {K : Type} [Field K] (f : K →+* BinaryLaurent) :
    BinaryResidues (binaryVal f) := by
  intro a h
  obtain ⟨g,hg⟩ := (LaurentSeries.val_le_one_iff_eq_coe BitField (f a)).mp h
  have bit : constantCoeff g=0 ∨ constantCoeff g=1 := by
    generalize constantCoeff g=c
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases bit with z|one
  · left
    change Valued.v (f a)<(1:ℤᵐ⁰)
    rw [←hg]
    exact val_small_of_constant_zero z
  · right
    change Valued.v (f (a-1))<(1:ℤᵐ⁰)
    rw [map_sub,map_one,←hg]
    have cmp := val_small_of_constant_zero (f:=g-1) (by simp [one])
    change Valued.v (inc g-1)<(1:ℤᵐ⁰)
    simpa only [map_sub,map_one] using cmp

/-- The continuing and escaping children give the two different residues
of the actual Artin–Schreier generator at the first departure from zero. -/
theorem zero_child_residues {k : ℕ} {L : Level k} (E : ZeroExpansion L) :
    let z : L.next.carrier := AdjoinRoot.root (stepPolynomial L.x)
    binaryVal (E.childHom false) z<1 ∧ binaryVal (E.childHom true) (z-1)<1 := by
  let z : L.next.carrier := AdjoinRoot.root (stepPolynomial L.x)
  refine ⟨?_,?_⟩
  · change Valued.v (E.childHom false z)<1
    rw [show E.childHom false z=inc (E.childRoot false) from E.child_root false]
    exact val_small_of_constant_zero (by simp)
  · change Valued.v (E.childHom true (z-1))<1
    rw [map_sub,map_one,show E.childHom true z=inc (E.childRoot true) from E.child_root true]
    simpa [ZeroExpansion.childRoot] using (val_small_of_constant_zero (f:=E.localRoot) (by simp))

/-- The two actual evaluations of the irreducible tower step, including the
residue fields, the restriction of their valuations and their common parameter. -/
theorem distinct_zero_children (k : ℕ) :
    let L := level k
    let E := zeroExpansion k
    let v := fun i => binaryVal (E.childHom i)
    (v false).valuationSubring≠(v true).valuationSubring ∧
      (∀ i, Nat.card (IsLocalRing.ResidueField (v i).valuationSubring)=2) ∧
      (∀ i a, v i (AdjoinRoot.of (stepPolynomial L.x) a)=binaryVal E.hom a) ∧
      ∃ a : L.carrier, ∀ i, v i (AdjoinRoot.of (stepPolynomial L.x) a)=WithZero.exp (-1:ℤ) := by
  dsimp only
  let L := level k
  let E := zeroExpansion k
  let z : L.next.carrier := AdjoinRoot.root (stepPolynomial L.x)
  obtain ⟨small,other⟩ := zero_child_residues E
  change binaryVal (E.childHom false) z<1 at small
  change binaryVal (E.childHom true) (z-1)<1 at other
  have unit : binaryVal (E.childHom true) z=1 := by
    have h := (binaryVal (E.childHom true)).map_add_eq_of_lt_right
      (show binaryVal (E.childHom true) (z-1)<binaryVal (E.childHom true) 1 by simpa using other)
    simpa using h
  refine ⟨?_,fun i => cardinal_at_binary_place _ (residues_of_binary_expansion _),
    fun i a => congrArg Valued.v (E.child_base i a),?_⟩
  · intro same
    have nz : z≠0 := fun eq => by simp [eq] at unit
    have mem : z⁻¹∈(binaryVal (E.childHom true)).valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff,map_inv₀,unit,inv_one]
    rw [←same,Valuation.mem_valuationSubring_iff,map_inv₀] at mem
    have pos := lt_of_le_of_ne zero_le' ((binaryVal (E.childHom false)).ne_zero_iff.mpr nz).symm
    exact ((one_lt_inv₀ pos).mpr small).not_ge mem
  · obtain ⟨a,ha⟩ := E.parameter
    refine ⟨a,fun i => ?_⟩
    change Valued.v (E.childHom i (AdjoinRoot.of (stepPolynomial L.x) a))=_
    rw [E.child_base,ha]
    simpa using LaurentSeries.valuation_X_pow BitField 1

end
end ConvexHoles.Tower
