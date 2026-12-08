import ColorfulKK.JointVariation

namespace ColorfulKK
open Finset CliquePowers.Entropy EntropyTuran.Mixture
open scoped Classical
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]

def binaryMix (p : ℝ) (hp : 0≤p) (hq : p≤1) (A B : Law α) := mix A B p (1-p) hp (by linarith) (by ring)

/-- Recover the first mixture component when the second is known. -/
theorem proposition6_14 (A B C D : Law α) {p : ℝ} (hp : 0<p) (hq : p≤1) {ε : ℝ} (last : tv C D≤ε)
    (all : tv (binaryMix p hp.le hq A C) (binaryMix p hp.le hq B D)≤ε) : tv A B≤2*ε/p := by
  let P := binaryMix p hp.le hq A C
  let Q := binaryMix p hp.le hq B D
  have pt (x : α) : p*|A.mass x-B.mass x| ≤ |P.mass x-Q.mass x|+(1-p)*|C.mass x-D.mass x| := by
    have eq : p*(A.mass x-B.mass x)=(P.mass x-Q.mass x)-(1-p)*(C.mass x-D.mass x) := by
      dsimp [P,Q,binaryMix,mix]; ring
    have h := abs_sub (P.mass x-Q.mass x) ((1-p)*(C.mass x-D.mass x))
    rw [←eq,abs_mul,abs_mul,abs_of_nonneg hp.le,abs_of_nonneg (sub_nonneg.mpr hq)] at h
    exact h
  have h := sum_le_sum (s:=univ) (fun x _=>pt x)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at h
  have step : p*tv A B≤tv P Q+(1-p)*tv C D := by unfold tv; linarith
  have pos := tv_nonneg C D
  apply (le_div_iff₀ hp).mpr
  linarith [mul_nonneg hp.le pos]

theorem tv_change_weight (P Q : Law α) {p q : ℝ} (p0 : 0≤p) (p1 : p≤1) (q0 : 0≤q) (q1 : q≤1) :
    tv (binaryMix p p0 p1 P Q) (binaryMix q q0 q1 P Q) = |p-q| * tv P Q := by
  simp only [tv,binaryMix,mix]
  have eq (x : α) : p*P.mass x+(1-p)*Q.mass x-(q*P.mass x+(1-q)*Q.mass x)=(p-q)*(P.mass x-Q.mass x) := by ring
  simp only [eq,abs_mul,←mul_sum]
  ring

theorem corollary6_15 (A B C D : Law α) {p q ε : ℝ} (hp : 0<p) (hp' : p≤1) (hq : 0≤q) (hq' : q≤1)
    (last : tv C D≤ε) (all : tv (binaryMix p hp.le hp' A C) (binaryMix q hq hq' B D)≤ε) :
    tv A B≤2*(ε+|p-q|)/p := by
  apply proposition6_14 A B C D hp hp' (by linarith [abs_nonneg (p-q)])
  have h := tv_triangle (binaryMix p hp.le hp' A C) (binaryMix q hq hq' B D) (binaryMix p hp.le hp' B D)
  rw [tv_change_weight,abs_sub_comm q p] at h
  linarith [mul_le_mul_of_nonneg_left (tv_le_one B D) (abs_nonneg (p-q))]

/-- Fix a good conditioning value. The weak cutoff also handles identical laws. -/
theorem proposition6_18 (P : Law α) (K L : α→Law β) {p : ℝ} (pp : 0<p) (_p1 : p<1) :
    1-p ≤ eventMass P ((support P).filter fun a=>tv (K a) (L a)≤tv (joint P K) (joint P L)/p) := by
  let d := tv (joint P K) (joint P L)
  let S := (support P).filter fun a=>tv (K a) (L a)≤d/p
  have eq : eventMass P S+eventMass P Sᶜ=1 := (sum_add_sum_compl S P.mass).trans P.total
  by_cases z : d=0
  · have zero : ∀a∈support P,tv (K a) (L a)=0 := by
      intro a ha
      have mean := tv_common_base P K L
      have dev := single_le_sum (s:=univ) (f:=fun a=>P.mass a*tv (K a) (L a))
        (fun a _=>mul_nonneg (P.nonneg a) (tv_nonneg ..)) (mem_univ a)
      change d=_ at mean
      have prod : P.mass a*tv (K a) (L a)=0 := le_antisymm (by linarith) (mul_nonneg (P.nonneg a) (tv_nonneg ..))
      exact (mul_eq_zero.mp prod).resolve_left ((mem_support ..).mp ha).ne'
    have full : S=support P := filter_true_of_mem (fun a ha=>by simp [zero a ha,z])
    have mass : eventMass P (support P)=1 := by
      change ∑a∈support P,P.mass a=1
      rw [←P.total]; apply sum_subset (subset_univ _)
      intro a _ h
      exact le_antisymm (le_of_not_gt fun pos=>h ((mem_support P a).mpr pos)) (P.nonneg a)
    change 1-p≤eventMass P S
    rw [full,mass]; linarith
  · have pos : 0<d := (tv_nonneg ..).lt_of_ne (Ne.symm z)
    have lower (a : α) (ha : a∈Sᶜ) : P.mass a*(d/p)≤P.mass a*tv (K a) (L a) := by
      by_cases pa : 0<P.mass a
      · have off := mem_compl.mp ha
        have gt : d/p<tv (K a) (L a) := lt_of_not_ge (fun yes=>off (mem_filter.mpr ⟨(mem_support ..).mpr pa,yes⟩))
        exact mul_le_mul_of_nonneg_left gt.le (P.nonneg a)
      · simp [le_antisymm (le_of_not_gt pa) (P.nonneg a)]
    have h := (sum_le_sum lower).trans (sum_le_univ_sum_of_nonneg (fun a=>mul_nonneg (P.nonneg a) (tv_nonneg ..)))
    rw [←sum_mul,←tv_common_base] at h
    change eventMass P Sᶜ*(d/p)≤d at h
    have cap : eventMass P Sᶜ≤p := (le_of_mul_le_mul_right (a:=d) (by
      have x := (div_le_iff₀ pp).mp (show (eventMass P Sᶜ*d)/p≤d by simpa [mul_div_assoc] using h)
      linarith) pos)
    change 1-p≤eventMass P S
    linarith

theorem proposition6_18_strict (P : Law α) (K L : α→Law β) {p : ℝ} (pp : 0<p)
    (positive : 0<tv (joint P K) (joint P L)) :
    1-p ≤ eventMass P ((support P).filter fun a=>tv (K a) (L a)<tv (joint P K) (joint P L)/p) := by
  let d := tv (joint P K) (joint P L)
  let S := (support P).filter fun a=>tv (K a) (L a)<d/p
  have tot : eventMass P S+eventMass P Sᶜ=1 := (sum_add_sum_compl S P.mass).trans P.total
  have lower (a : α) (ha : a∈Sᶜ) : P.mass a*(d/p)≤P.mass a*tv (K a) (L a) := by
    rcases (P.nonneg a).eq_or_lt with hz|pos
    · simp [←hz]
    · exact mul_le_mul_of_nonneg_left (not_lt.mp fun lt=>mem_compl.mp ha
        (mem_filter.mpr ⟨(mem_support P a).mpr pos,lt⟩)) pos.le
  have h := (sum_le_sum lower).trans (sum_le_univ_sum_of_nonneg (fun a=>mul_nonneg (P.nonneg a) (tv_nonneg ..)))
  rw [←sum_mul,←tv_common_base] at h
  change eventMass P Sᶜ*(d/p)≤d at h
  rw [←mul_div_assoc] at h
  have cap := (div_le_iff₀ pp).mp h
  rw [mul_comm d p] at cap
  have above : eventMass P Sᶜ≤p := le_of_mul_le_mul_right cap positive
  change 1-p≤eventMass P S
  linarith

theorem proposition6_18_zero_case (P : Law α) (K : α→Law β) (p : ℝ) :
    ((support P).filter fun a=>tv (K a) (K a)<tv (joint P K) (joint P K)/p)=∅ := by simp

end
end ColorfulKK
