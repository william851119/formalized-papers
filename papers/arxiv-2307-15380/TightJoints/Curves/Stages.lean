import TightJoints.Timestamp
import TightJoints.Curves.Derivative
import Mathlib.Order.Interval.Finset.Fin

namespace TightJoints.Curves

open Finset MvPolynomial KKEntropy.Joints
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P] {n : ℕ}

/-- Definition 3.4 as used in Section 5: a point's visits are in increasing
derivative order. The time coordinates start at zero. -/
structure Timestamp (P : Type*) [Fintype P] (n : ℕ) where
  time : Event P n ≃ Fin (Fintype.card (Event P n))
  increasing : ∀ p, StrictMono (fun k => time (p,k))

namespace Timestamp
variable (T : Timestamp P n)

def count (p : P) (t : ℕ) :=
  ((univ : Finset (Fin (n+1))).filter fun k => (T.time (p,k)).val < t).card

theorem count_le (p : P) (t : ℕ) : T.count p t ≤ n+1 := by
  simpa [count] using (card_filter_le (s := univ) (p := fun k : Fin (n+1) => (T.time (p,k)).val<t))

theorem prior_iff (p : P) (k : Fin (n+1)) (t : ℕ) :
    k.val < T.count p t ↔ (T.time (p,k)).val < t := by
  let U := (univ : Finset (Fin (n+1))).filter fun r => (T.time (p,r)).val < t
  change k.val < U.card ↔ _
  by_cases early : (T.time (p,k)).val < t
  · apply iff_of_true _ early
    have incl : Iic k ⊆ U := fun a ha => mem_filter.mpr ⟨mem_univ _,
      lt_of_le_of_lt ((T.increasing p).monotone (mem_Iic.mp ha)) early⟩
    have h := card_le_card incl
    rw [Fin.card_Iic] at h
    omega
  · apply iff_of_false _ early
    have incl : U ⊆ Iio k := by
      intro a ha
      apply mem_Iio.mpr
      by_contra! late
      exact early (lt_of_le_of_lt ((T.increasing p).monotone late) (mem_filter.mp ha).2)
    exact not_lt_of_ge ((card_le_card incl).trans_eq (Fin.card_Iio k))

theorem count_all (p : P) : T.count p (Fintype.card (Event P n)) = n+1 := by
  rw [count, filter_true_of_mem (fun k _ => (T.time (p,k)).isLt), card_univ, Fintype.card_fin]

end Timestamp
namespace Configuration
variable {K L : Type*} [Field K] {d : ℕ} (C : TightJoints.Curves.Configuration K P L d)

def timedTests (T : Timestamp P n) (t : ℕ) (p : P) : Finset (Kakeya.Exponent d) :=
  (Kakeya.boundedExponents d n).filter fun a => ∃ k : Fin (n+1), k.val = a.degree ∧
    (T.time (p,k)).val < t ∧ ∀ i, let l := C.pick p i
      (∑ q ∈ C.curvePoints l, T.count q (T.time (p,k)).val) ≤
        C.cost l*n + ((C.curvePoints l).card-C.cost l)*(a.degree-a i)

omit [Fintype P] in
theorem zero_of_high {f : Ambient d K} (deg : f.totalDegree ≤ n) (p : P)
    (van : Kakeya.Vanishes (n+1) (C.point p) f) : f = 0 := by
  apply (pull (C.chart p)).injective
  rw [map_zero]
  apply MvPolynomial.ext
  intro a
  rw [coeff_zero]
  by_cases low : a.degree ≤ n
  · exact (C.vanishes_iff_coefficients ..).mp van a (by omega)
  · exact notMem_support_iff.mp (fun mem => low ((le_totalDegree mem).trans ((degree_pull ..).trans deg)))

/-- The point conclusion of Lemma 5.2, for any timestamp and terminating time. -/
theorem lemma5_2_points (T : Timestamp P n) (t : ℕ) {f : Ambient d K} (deg : f.totalDegree ≤ n)
    (conditions : ∀ p, ∀ a ∈ C.timedTests T t p, C.derivative p a f=0) :
    ∀ p, Kakeya.Vanishes (T.count p t) (C.point p) f := by
  classical
  let B := (univ ×ˢ Kakeya.boundedExponents d n).filter fun pair : P × Kakeya.Exponent d =>
    C.coefficient pair.1 pair.2 f ≠ 0 ∧
    ∃ r : Fin (n+1), r.val = pair.2.degree ∧ (T.time (pair.1,r)).val < t
  have test_zero (p : P) (a : Kakeya.Exponent d) (k : Fin (n+1)) (sz : k.val = a.degree)
      (within : (T.time (p,k)).val < t) (bad : C.coefficient p a f ≠ 0) : (p,a)∈B := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,Kakeya.mem_boundedExponents.mpr (show a.degree ≤ n by omega)⟩,
      bad,k,sz,within⟩
  intro q
  apply (C.vanishes_iff_coefficients ..).mpr
  intro a small
  by_contra nz
  have deg_a := T.count_le q t
  let k : Fin (n+1) := ⟨a.degree,by omega⟩
  have e := test_zero q a k rfl ((T.prior_iff q k t).mp small) nz
  let time (b : P × Kakeya.Exponent d) : ℕ :=
    if h : b.2.degree < n+1 then (T.time (b.1,⟨b.2.degree,h⟩)).val else 0
  obtain ⟨⟨p,b⟩,hb,least⟩ := exists_min_image B time ⟨_,e⟩
  obtain ⟨_,bnz,r,hr,within⟩ := mem_filter.mp hb
  change r.val = b.degree at hr
  change (T.time (p,r)).val < t at within
  have below : b.degree<n+1 := by omega
  have time_b : time (p,b)=(T.time (p,r)).val := by
    simp only [time,dif_pos below]; congr 3; exact Fin.ext hr.symm
  have known (u : P) : Kakeya.Vanishes (T.count u (T.time (p,r)).val) (C.point u) f := by
    apply (C.vanishes_iff_coefficients ..).mpr
    intro c earlier
    by_contra cnz
    have lim := T.count_le u (T.time (p,r)).val
    let s : Fin (n+1) := ⟨c.degree,by omega⟩
    have before := (T.prior_iff u s _).mp earlier
    have min := least (u,c) (test_zero u c s rfl (before.trans within) cnz)
    rw [time_b] at min
    have eq : time (u,c)=(T.time (u,s)).val := dif_pos (show c.degree<n+1 from s.isLt)
    exact before.not_ge (eq ▸ min)
  have lower_zero : Kakeya.Vanishes b.degree (C.point p) f := by
    apply (C.vanishes_iff_coefficients ..).mpr
    intro c hc
    apply (C.vanishes_iff_coefficients ..).mp (known p) c
    let s : Fin (n+1) := ⟨c.degree,by omega⟩
    exact (T.prior_iff p s _).mpr ((T.increasing p) (show s<r by change c.degree<r.val; omega))
  have other (u : P) : T.count u (T.time (p,r)).val ≤ n := by
    by_contra! high
    have eq : T.count u (T.time (p,r)).val=n+1 := le_antisymm (T.count_le ..) high
    have zero := C.zero_of_high deg u (eq ▸ known u)
    exact bnz (zero ▸ map_zero _)
  have top := C.derivative_top p b f lower_zero
  by_cases tested : b ∈ C.timedTests T t p
  · exact bnz (top.symm.trans (conditions p b tested))
  · have gap : ¬ ∀ i, let l := C.pick p i
        (∑ u ∈ C.curvePoints l, T.count u (T.time (p,r)).val) ≤
         C.cost l*n + ((C.curvePoints l).card-C.cost l)*(b.degree-b i) :=
      fun h => tested (mem_filter.mpr ⟨Kakeya.mem_boundedExponents.mpr (by omega),r,hr,within,h⟩)
    obtain ⟨i,hi⟩ := not_forall.mp gap
    exact bnz (top.symm.trans (C.derivative_zero_of_curve p b i _ deg other known (lt_of_not_ge hi)))

end Configuration
end
end TightJoints.Curves
