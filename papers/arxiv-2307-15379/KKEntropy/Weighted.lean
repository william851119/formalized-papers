import KKEntropy.OrderingSum
import KKEntropy.Finner
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

namespace KKEntropy.Weighted
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def total (w : Finset V→ℕ) (k : ℕ) := ∑ S∈(univ : Finset V).powersetCard k,w S

/-- The geometric mean of the weights of the facets of a d-set. -/
def weight (w : Finset V→ℕ) (d : ℕ) (D : Finset V) : ℝ :=
  (∏ v∈D, (w (D.erase v):ℝ))^(1/(d:ℝ))

def facetProduct (w : Finset V→ℕ) (d : ℕ) (D : Finset V) : ℝ :=
  ∏ v∈D, (w (D.erase v):ℝ)^(1/((d:ℝ)-1))

omit [Fintype V] in
theorem weight_power (w : Finset V→ℕ) {d : ℕ} (hd : 2≤d) (D : Finset V) :
    weight w d D^((d:ℝ)/((d:ℝ)-1))=facetProduct w d D := by
  have pos : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  rw [weight,←rpow_mul (prod_nonneg (fun _ _ => Nat.cast_nonneg _)),
    show 1/(d:ℝ)*(d/((d:ℝ)-1))=1/((d:ℝ)-1) by field_simp]
  exact (Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _).symm

omit [Fintype V] in
private theorem support_image {k : ℕ} (x : Fin k→V) : Distinct.support x=univ.image x := by
  ext v
  simp [Distinct.support]

private def orderedWeight {I : Type*} [Fintype I] (w : Finset V→ℕ) (x : I→V) : ℝ :=
  if Function.Injective x then (w (univ.image x):ℝ) else 0

private theorem sum_orderedWeight {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} (size : Fintype.card I=k)
    (w : Finset V→ℕ) : (∑ y : I→V, orderedWeight w y)=(k.factorial:ℝ)*(total w k:ℝ) := by
  let e := Fintype.equivFinOfCardEq size
  let g : (Fin k→V) ≃ (I→V) := Equiv.arrowCongr e.symm (Equiv.refl _)
  have map (x : Fin k→V) : (univ.image (g x))=univ.image x := by
    ext v
    simp only [mem_image,mem_univ,true_and]
    exact ⟨fun ⟨j,h⟩ => ⟨e j,h⟩, fun ⟨j,h⟩ => ⟨e.symm j,by simpa [g] using h⟩⟩
  have inj (x : Fin k→V) : Function.Injective (g x) ↔ Function.Injective x := by
    change Function.Injective (x ∘ e) ↔ _
    constructor
    · intro h a b eq
      obtain ⟨a,rfl⟩ := e.surjective a
      obtain ⟨b,rfl⟩ := e.surjective b
      exact congrArg e (h eq)
    · exact fun h => h.comp e.injective
  rw [←g.sum_comp (orderedWeight w)]
  have counted := Distinct.sum_orderings k (fun x => orderedWeight w (g x)) (fun S => (w S:ℝ))
    (fun x nd => by
      rw [orderedWeight,if_pos ((inj x).mpr (List.nodup_ofFn.mp nd)),map,support_image])
    (fun x bad => by
      rw [orderedWeight,if_neg (fun h => bad (List.nodup_ofFn.mpr ((inj x).mp h)))])
  simpa only [total,Nat.cast_sum] using counted

omit [Fintype V] in
private theorem restricted_image {d : ℕ} (x : Fin d→V) (j : Fin d) :
    (univ.image (project (univ.erase j) x))=(univ.erase j).image x := by
  ext v
  simp [project]

omit [Fintype V] in
private theorem facets_of_injection (w : Finset V→ℕ) {d : ℕ} (x : Fin d→V)
    (inj : Function.Injective x) :
    (∏ j, orderedWeight w (project (univ.erase j) x)^(1/((d:ℝ)-1))) =
      facetProduct w d (Distinct.support x) := by
  rw [facetProduct,support_image,prod_image (fun _ _ _ _ e => inj e)]
  apply prod_congr rfl
  intro j _
  have restricted : Function.Injective (project (univ.erase j) x) :=
    fun _ _ h => Subtype.ext (inj h)
  rw [orderedWeight,if_pos restricted,restricted_image,image_erase inj]

theorem ordered_bound (w : Finset V→ℕ) {d : ℕ} (hd : 2≤d) :
    (d.factorial:ℝ)*(∑ D∈(univ : Finset V).powersetCard d,facetProduct w d D) ≤
      (((d-1).factorial:ℝ)*(total w (d-1):ℝ))^((d:ℝ)/((d:ℝ)-1)) := by
  let S (j : Fin d) := univ.erase j
  let f (j : Fin d) (x : S j→V) := orderedWeight w x
  have fn (j : Fin d) (x : S j→V) : 0≤f j x := by
    dsimp [f,orderedWeight]
    split <;> positivity
  have sz (j : Fin d) : Fintype.card (S j)=d-1 := by simp [S]
  have cover (i : Fin d) : d-1≤(univ.filter (fun j => i∈S j)).card := by
    have eq : univ.filter (fun j => i∈S j)=univ.erase i := by ext j; simp [S,ne_comm]
    rw [eq,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  let H (x : Fin d→V) := ∏ j, f j (project (S j) x)^(1/((d:ℝ)-1))
  have bound := finner_finite (V:=fun _ => V) S (show 0<d-1 by omega) cover f fn
  rw [Nat.cast_sub (show 1≤d by omega),Nat.cast_one] at bound
  have hsum (j : Fin d) : (∑ x,f j x)=((d-1).factorial:ℝ)*(total w (d-1):ℝ) :=
    sum_orderedWeight (sz j) w
  simp only [hsum,prod_const,card_univ,Fintype.card_fin] at bound
  have idpow (a : ℝ) (ha : 0≤a) : (a^(1/((d:ℝ)-1)))^d=a^((d:ℝ)/((d:ℝ)-1)) := by
    rw [←Real.rpow_mul_natCast ha]
    congr 1
    ring
  rw [idpow _ (by positivity)] at bound
  have count := Distinct.sum_orderings d (fun x => if Function.Injective x then H x else 0) (facetProduct w d)
    (fun x nd => by rw [if_pos (List.nodup_ofFn.mp nd)]; exact facets_of_injection w x (List.nodup_ofFn.mp nd))
    (fun x bad => by rw [if_neg (fun h => bad (List.nodup_ofFn.mpr h))])
  rw [←count]
  apply le_trans _ bound
  apply sum_le_sum
  intro x _
  split
  · exact le_rfl
  · exact prod_nonneg (fun j _ => rpow_nonneg (fn j _) _)

/-- Theorem 5.5. Apply generalized Hölder to all one-coordinate
omissions, then divide out the orderings of sets and their facets. -/
theorem theorem5_5 (w : Finset V→ℕ) {d : ℕ} (hd : 2≤d) :
    (∑ D∈(univ : Finset V).powersetCard d, (weight w d D)^((d:ℝ)/((d:ℝ)-1))) ≤
      ((d-1).factorial:ℝ)^(1/((d:ℝ)-1))/(d:ℝ)*(total w (d-1):ℝ)^((d:ℝ)/((d:ℝ)-1)) := by
  simp_rw [weight_power w hd]
  let u : ℝ := (d-1).factorial
  let p : ℝ := (d:ℝ)/((d:ℝ)-1)
  let q : ℝ := 1/((d:ℝ)-1)
  have pos : 0<u := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have denom : (d:ℝ)-1≠0 := by
    have h : (2:ℝ)≤d := by exact_mod_cast hd
    linarith
  have ex : p=q+1 := by dsimp [p,q]; field_simp; ring
  have fact : (d.factorial:ℝ)=(d:ℝ)*u := by
    have h := Nat.factorial_succ (d-1)
    rw [show d-1+1=d by omega] at h
    dsimp only [u]
    exact_mod_cast h
  have bound := ordered_bound w hd
  rw [fact,mul_rpow pos.le (Nat.cast_nonneg _)] at bound
  change ((d:ℝ)*u)*_ ≤ u^p*(total w (d-1):ℝ)^p at bound
  have power : u^p=u^q*u := by rw [ex,rpow_add pos,rpow_one]
  rw [power] at bound
  change _ ≤ u^q/(d:ℝ)*(total w (d-1):ℝ)^p
  apply (mul_le_mul_iff_right₀ (mul_pos dp pos)).mp
  calc
    _ ≤ _ := bound
    _ = _ := by field_simp

end
end KKEntropy.Weighted
