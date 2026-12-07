import AlmostNets.Irreducibles
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.AdjoinRoot

/-! The Möbius formula for the exact number of possible radices in §2. -/
namespace AlmostNets
open Polynomial Finset
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
variable (q : ℕ) [Fact q.Prime]

private theorem root_fiber_card {t : ℕ} (ht : t≠0) [Fintype (GaloisField q t)]
    (p : (ZMod q)[X]) (monic : p.Monic) (irr : Irreducible p) (hp : p.natDegree ∣ t) :
    (univ.filter fun x : GaloisField q t ↦ minpoly (ZMod q) x=p).card=p.natDegree := by
  letI : Fact (Irreducible p) := ⟨irr⟩
  let K := AdjoinRoot p
  have dim : Module.finrank (ZMod q) K = p.natDegree := finrank_quotient_span_eq_natDegree
  haveI : Module.Finite (ZMod q) K := (AdjoinRoot.powerBasis monic.ne_zero).finite
  haveI : Finite K := Module.finite_of_finite (ZMod q)
  have h := FiniteField.card_algHom_of_finrank_dvd (F:=ZMod q) (K:=K) (L:=GaloisField q t) (by rwa [dim,GaloisField.finrank q ht])
  let E := GaloisField q t
  let e : {x : E // x ∈ p.aroots E} ≃ ↥(univ.filter fun x : E ↦ minpoly (ZMod q) x=p) :=
    Equiv.subtypeEquivProp (funext fun x ↦ propext (by
      simp only [mem_filter,mem_univ,true_and]
      rw [eq_comm (a:=minpoly (ZMod q) x),minpoly.eq_iff_aeval_eq_zero irr monic]
      rw [mem_aroots]
      simp [monic.ne_zero]))
  have size := Fintype.card_congr ((AdjoinRoot.equiv E (ZMod q) p monic.ne_zero).trans e)
  simpa only [Fintype.card_coe] using (size.symm.trans (h.trans dim))

theorem mem_coordinatePolynomials {t : ℕ} (ht : t≠0) (p : (ZMod q)[X]) :
    p ∈ coordinatePolynomials q t ↔ p.Monic ∧ Irreducible p ∧ p.natDegree=t := by
  refine ⟨coordinate_spec q t p,?_⟩
  rintro ⟨monic,irr,deg⟩
  letI : Fintype (GaloisField q t) := Fintype.ofFinite _
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(univ.filter fun x : GaloisField q t ↦ minpoly (ZMod q) x=p).card by
    rw [root_fiber_card q ht p monic irr (deg ▸ dvd_refl _),deg]; omega)
  have eq := (mem_filter.mp hx).2
  apply mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
  change (minpoly (ZMod q) x).natDegree=t
  rw [eq,deg]

private theorem sum_minimal_degrees (t : ℕ) (ht : t≠0) :
    ∑ i ∈ t.divisors, i*(coordinatePolynomials q i).card = q^t := by
  let E := GaloisField q t
  letI : Fintype E := Fintype.ofFinite _
  let deg (x : E) := (minpoly (ZMod q) x).natDegree
  have divides (x : E) : deg x ∣ t := minpoly_degree_dvd q t ht x
  have total := card_eq_sum_card_fiberwise (s:=univ) (t:=t.divisors) (f:=deg)
    (fun x _ ↦ Nat.mem_divisors.mpr ⟨divides x,ht⟩)
  have count (i : ℕ) (hi : i∈t.divisors) :
      (univ.filter fun x : E ↦ deg x=i).card=i*(coordinatePolynomials q i).card := by
    let S := univ.filter fun x : E ↦ deg x=i
    have ip := Nat.pos_of_mem_divisors hi
    have maps (x : E) (hx : x∈S) : minpoly (ZMod q) x ∈ coordinatePolynomials q i := by
      have alg := Algebra.IsIntegral.isIntegral (R:=ZMod q) x
      exact (mem_coordinatePolynomials q ip.ne' _).2 ⟨minpoly.monic alg,minpoly.irreducible alg,(mem_filter.mp hx).2⟩
    change S.card=_
    rw [card_eq_sum_card_fiberwise maps]
    have each (p : (ZMod q)[X]) (hp : p ∈ coordinatePolynomials q i) :
        (S.filter fun x ↦ minpoly (ZMod q) x=p).card=i := by
      obtain ⟨hm,hir,degree⟩ := coordinate_spec q i p hp
      have equal : S.filter (fun x ↦ minpoly (ZMod q) x=p) = univ.filter (fun x : E ↦ minpoly (ZMod q) x=p) := by
        ext x
        simp only [S,mem_filter,mem_univ,true_and,deg]
        exact and_iff_right_of_imp fun e ↦ e ▸ degree
      rw [equal,root_fiber_card q ht p hm hir (degree ▸ (Nat.mem_divisors.mp hi).1),degree]
    rw [sum_congr rfl each]
    simp [mul_comm]
  rw [← sum_congr rfl count,←total,card_univ,← Nat.card_eq_fintype_card]
  exact GaloisField.card q t ht

/-- Multiplying the paper's Möbius formula by t keeps both sides integral. -/
theorem irreducible_count_moebius (t : ℕ) (ht : t≠0) :
    ∑ pair ∈ t.divisorsAntidiagonal, (ArithmeticFunction.moebius pair.1 : ℤ)*(q:ℤ)^pair.2 =
      (t:ℤ)*(coordinatePolynomials q t).card := by
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f:=fun i : ℕ ↦ (i:ℤ)*(coordinatePolynomials q i).card) (g:=fun i : ℕ ↦ (q:ℤ)^i)).mp _ t (Nat.pos_of_ne_zero ht)
  intro n hn
  exact_mod_cast sum_minimal_degrees q n hn.ne'

end
end AlmostNets
