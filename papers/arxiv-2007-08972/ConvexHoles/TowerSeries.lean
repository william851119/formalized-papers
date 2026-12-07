import ConvexHoles.TowerBranches
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

namespace ConvexHoles.Tower
open PowerSeries
noncomputable section

abbrev Series := PowerSeries Constants

private def liftCoeff (f : Series) (c : Constants) (n : ℕ) : Constants :=
  if h : n=0 then c else
    f.coeff n - (if 2∣n then (liftCoeff f c (n/2))^2 else 0)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- The unique Artin–Schreier branch with prescribed constant term. -/
def liftRoot (f : Series) (c : Constants) : Series := PowerSeries.mk (liftCoeff f c)

@[simp] theorem liftRoot_zero (f : Series) (c : Constants) : constantCoeff (liftRoot f c)=c := by
  rw [←coeff_zero_eq_constantCoeff,liftRoot,coeff_mk,liftCoeff,dif_pos rfl]

private theorem coeff_sq (g : Series) (n : ℕ) :
    (g^2).coeff n = if 2∣n then (g.coeff (n/2))^2 else 0 := by
  have frob : g^2 = PowerSeries.map (frobenius Constants 2) (g.expand 2 (by decide)) :=
    (MvPowerSeries.map_frobenius_expand (σ:=Unit) (R:=Constants) 2 (by decide) (f:=g)).symm
  rw [frob,coeff_map,PowerSeries.coeff_expand,frobenius_def]
  split_ifs <;> simp

theorem liftRoot_equation (f : Series) (c : Constants) (atZero : c^2+c=constantCoeff f) :
    (liftRoot f c)^2+liftRoot f c=f := by
  ext n
  rw [map_add,coeff_sq]
  by_cases h : n=0
  · subst n
    simpa [coeff_zero_eq_constantCoeff] using atZero
  · simp only [liftRoot,coeff_mk]
    conv_lhs => rhs; rw [liftCoeff, dif_neg h]
    split_ifs <;> simp

theorem liftRoot_unique {f g : Series} (c : Constants) (constant : constantCoeff g=c)
    (equation : g^2+g=f) : g=liftRoot f c := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n=0
    · subst n
      simpa [coeff_zero_eq_constantCoeff] using constant
    have H := congrArg (fun u : Series => u.coeff n) equation
    change coeff n (g^2+g)=coeff n f at H
    rw [map_add,coeff_sq] at H
    have smaller := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide))
    simp only [liftRoot,coeff_mk] at smaller ⊢
    rw [liftCoeff,dif_neg zero,←smaller,←H]
    abel

/-- A local coordinate x with a specified nonzero residue. -/
abbrev LocalCoordinate (u : Constantsˣ) := {x : Series // constantCoeff x=u}

def nextCoordinate {u : Constantsˣ} (x : LocalCoordinate u) (z : ↥roots) :
    LocalCoordinate (Units.mk0 (z : Constants) (mem_roots.mp z.property).2 / u) :=
  ⟨liftRoot (x.val^3) z * invOfUnit x.val u, by simp [div_eq_mul_inv]⟩

def localCoordinate {k : ℕ} (b : Branch k) :
    (i : ℕ) → (hi : i≤k) → LocalCoordinate (residue b i hi)
  | 0, _ => ⟨PowerSeries.C (b.1 : Constants) + PowerSeries.X,by simp [residue]⟩
  | i+1, h => nextCoordinate (localCoordinate b i (by omega)) (b.2 ⟨i,h⟩)

/-- The constructed power series satisfy both equations of the tower,
with T=x₁−x₁(0) a local parameter on every split branch. -/
theorem local_equations {k i : ℕ} (b : Branch k) (hi : i<k) :
    let x := (localCoordinate b i hi.le).val
    let z := liftRoot (x^3) (b.2 ⟨i,hi⟩)
    z^2+z=x^3 ∧ (localCoordinate b (i+1) hi).val*x=z := by
  dsimp only
  constructor
  · apply liftRoot_equation
    rw [map_pow,(localCoordinate b i hi.le).property,cube_unit _ (residue b i hi.le).ne_zero]
    exact root_equation (b.2 ⟨i,hi⟩).property
  · change (_ * invOfUnit _ _) * _ = _
    rw [mul_assoc,invOfUnit_mul _ _ (localCoordinate b i hi.le).property,mul_one]

def restrict {k j : ℕ} (b : Branch k) (h : j≤k) : Branch j :=
  (b.1,fun i => b.2 (Fin.castLE h i))

theorem residue_restrict {k j : ℕ} (b : Branch k) (h : j≤k) (i : ℕ) (hi : i≤j) :
    residue (restrict b h) i hi = residue b i (hi.trans h) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [residue]
    rw [ih (by omega)]
    rfl

theorem localCoordinate_restrict {k j : ℕ} (b : Branch k) (h : j≤k) (i : ℕ) (hi : i≤j) :
    (localCoordinate (restrict b h) i hi).val = (localCoordinate b i (hi.trans h)).val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [localCoordinate,nextCoordinate]
    rw [ih (by omega),residue_restrict]
    rfl

end
end ConvexHoles.Tower
