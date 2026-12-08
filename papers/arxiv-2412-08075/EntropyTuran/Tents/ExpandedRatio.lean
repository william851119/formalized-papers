import EntropyTuran.Tents.ExpandedPattern
import EntropyTuran.Tents.ExpandedEntropy
import Mathlib.Analysis.SpecificLimits.Basic

namespace EntropyTuran.Tents.Expanded
open CliquePowers CliquePowers.Entropy Extremal Finset Filter Real
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {s r k c d : ℕ} {G : Finset (Finset V)}

private theorem finite_series (P : Law (Ordered G k)) (symm : Spectral.Symmetric P)
    (hs : 0<s) (sk : s<k) (kr : k≤r) (sc : s≤c) (dc : d≤c) (big : c+1≤k) (short : d+2≤k)
    (uni : Uniform G k) (free : ¬Hom (pattern s r k) G) (N : ℕ) :
    exp (increment P (c+1)-increment P (d+1)) *
      (∑t∈range N,exp (increment P (d+2)-increment P (d+1))^t) ≤ (r-c:ℕ) := by
  let U := increment P (d+1)
  let p := exp (increment P (d+2)-U)
  let A := exp (increment P (c+1)-U)
  cases N with
  | zero => simp
  | succ n =>
    let Z := exp (faceEntropy P c+(n+1:ℕ)*U)
    have h := finite_mixture (N:=n+1) P symm dc big short (by omega : 0<r-c)
      (overlap hs sk kr sc dc big short uni free)
    have factor (t : Fin (n+1)) :
        exp (faceEntropy P c+increment P (c+1)+t.val*increment P (d+2)+
          (n+1-1-t.val:ℕ)*increment P (d+1)) = p^t.val * (A*Z) := by
      dsimp only [p,A,Z,U]
      rw [←exp_nat_mul,←exp_add,←exp_add]
      have le : t.val≤n := by omega
      simp only [Nat.add_sub_cancel,Nat.cast_sub le,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    simp only [factor,←sum_mul,Fin.sum_univ_eq_sum_range] at h
    change A*(∑t∈range (n+1),p^t)≤_
    apply le_of_mul_le_mul_right (a:=Z) _ (exp_pos _)
    calc _ = (∑t∈range (n+1),p^t)*(A*Z) := by ring
         _ ≤ _ := h

private theorem series_bound {A p M : ℝ} (ap : 0<A) (pp : 0≤p)
    (cap : ∀n : ℕ,A*(∑t∈range n,p^t) ≤ M) : A≤M*(1-p) := by
  have lt : p<1 := by
    by_contra! ge
    obtain ⟨n,hn⟩ := exists_nat_gt (M/A)
    have sum : (n:ℝ)≤∑t∈range n,p^t := by
      simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
        (sum_le_sum (s:=range n) (fun t _=>one_le_pow₀ ge (n:=t)))
    have tooBig := (div_lt_iff₀ ap).mp hn
    linarith [mul_le_mul_of_nonneg_left sum ap.le,cap n]
  have bound := le_of_tendsto ((hasSum_geometric_of_lt_one pp lt).tendsto_sum_nat.const_mul A)
    (Eventually.of_forall cap)
  exact (div_le_iff₀ (sub_pos.mpr lt)).mp (by simpa only [div_eq_mul_inv] using bound)

/-- Lemma 8.4. The entropy ratios have a positive gap extracted from the
geometric series indexed by the possible distinguished vertices. -/
theorem lemma8_4 (P : Law (Ordered G k)) (symm : Spectral.Symmetric P)
    (hs : 0<s) (sk : s<k) (kr : k≤r) (uni : Uniform G k) (free : ¬Hom (pattern s r k) G)
    (i j : ℕ) (ip : 1 ≤ i) (small : i ≤ k-s) (ij : i ≤ j) (jk : j < k) :
    ratio P i / ((r-k+i:ℕ):ℝ) ≤ ratio P (j+1) - ratio P j := by
  let c := k-i
  let d := k-j-1
  have sc : s≤c := by dsimp [c]; omega
  have dc : d≤c := by dsimp [c,d]; omega
  have big : c+1≤k := by dsimp [c]; omega
  have short : d+2≤k := by dsimp [d]; omega
  have result := series_bound (exp_pos _) (exp_pos _).le
    (finite_series P symm hs sk kr sc dc big short uni free)
  have si : k+1-i=c+1 := by dsimp [c]; omega
  have sj : k+1-j=d+2 := by dsimp [d]; omega
  have sn : k+1-(j+1)=d+1 := by dsimp [d]; omega
  have rat (v : ℕ) (m : ℕ) (idx : k+1-v=m) :
      exp (increment P m-increment P (d+1))=ratio P v/ratio P (j+1) := by
    unfold ratio; rw [idx,sn,←exp_sub]
    congr 1; ring
  rw [rat i _ si,rat j _ sj] at result
  have count : r-c=r-k+i := by dsimp [c]; omega
  rw [count] at result
  have pos : 0<((r-k+i:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  apply (div_le_iff₀ pos).mpr
  have arg := (div_le_iff₀ (ratio_positive P (j+1))).mp result
  have eq : (1-ratio P j/ratio P (j+1))*ratio P (j+1)=ratio P (j+1)-ratio P j := by
    field_simp [(ratio_positive P (j+1)).ne']
  rw [mul_assoc,eq,mul_comm] at arg
  exact arg

end
end EntropyTuran.Tents.Expanded
